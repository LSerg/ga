#define _GNU_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <inttypes.h>
#include <pthread.h>
#include <unistd.h>
#include <time.h>
#include <sys/random.h>
#include <signal.h>
#include <stdatomic.h>
#include <sys/mman.h> /* mlockall */

#include <openssl/sha.h>
#include <openssl/evp.h>
#include <openssl/ripemd.h>
#include <secp256k1.h>

#ifndef BATCH_MAX
#define BATCH_MAX 8192
#endif

// ---------------- CONFIG (fixed window + debug count) ----------------
#ifndef WINDOW
#define WINDOW 256
#endif
#ifndef DEBUG_N
#define DEBUG_N 4
#endif
// ---------------------------------------------------------------------

// === CONFIG DEFAULTS ===
static const char *DEF_START_HEX = "000000000000000000000000000000000000000000000040000000
0000000000";
static const char *DEF_END_HEX   = "00000000000000000000000000000000000000000000007FFFFFFF
FFFFFFFFFF";

// === GLOBALS ===
static volatile sig_atomic_t stop_requested = 0;
static atomic_uint_fast64_t g_total_keys = 0;
static atomic_uint_fast64_t g_total_found = 0;

// signal handler
static void handle_sigint(int sig){ (void)sig; stop_requested = 1; }

// === base58 small impl & prefix matcher ===
static const char B58_ALPHABET[] = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuv
wxyz";

static int b58_prefix_match(const uint8_t bin25[25], const char *prefix, size_t prefix_len
){
    int zcount = 0;
    while(zcount < 25 && bin25[zcount] == 0) zcount++;
    int size = (25 - zcount) * 138 / 100 + 1;
    uint8_t *buf = malloc((size_t)size);
    if(!buf) return 0;
    memset(buf,0,(size_t)size);
    for(int i=zcount;i<25;i++){
        unsigned int carry = bin25[i];
        for(int j=size-1;j>=0;j--){
            unsigned int v = carry + 256u * buf[j];
            buf[j] = v % 58u; carry = v / 58u;
        }
    }
    size_t produced = 0;
    for(int i=0;i<zcount && produced<prefix_len;i++){
        if(prefix[produced] != '1'){ free(buf); return 0; }
        produced++;
    }
    int idx=0; while(idx<size && buf[idx]==0) idx++;
    for(int p=idx; p<size && produced<prefix_len; ++p){
        if(prefix[produced] != B58_ALPHABET[buf[p]]){ free(buf); return 0; }
        produced++;
    }
    free(buf);
    return produced >= prefix_len;
}

// full base58 encode (for final output)
static int b58_encode_full(const uint8_t *bin, size_t binsz, char *out, size_t outsz){
    size_t zcount=0; while(zcount < binsz && bin[zcount]==0) zcount++;
    size_t size = (binsz - zcount)*138/100 + 1;
    uint8_t *buf = malloc(size); if(!buf) return 0;
    memset(buf,0,size);
    for(size_t i=zcount;i<binsz;i++){
        unsigned int carry = bin[i];
        for(size_t j=size;j-- > 0;){ unsigned int v = carry + 256u * buf[j]; buf[j] = v %
58u; carry = v / 58u; }
    }
    size_t i=0; while(i<size && buf[i]==0) i++;
    size_t needed = zcount + (size - i) + 1;
    if(needed > outsz){ free(buf); return 0; }
    size_t k=0;
    for(size_t t=0;t<zcount;t++) out[k++]='1';
    for(size_t p=i;p<size;p++) out[k++] = B58_ALPHABET[buf[p]];
    out[k]=0; free(buf); return 1;
}

// === small helpers ===
static inline void hexstr_to_bin32(const char *hex, uint8_t out[32]){ for(int i=0;i<32;i++
){ unsigned int v=0; sscanf(hex + 2*i, "%2x", &v); out[i] = (uint8_t)v; } }

static inline void be32_add(uint8_t v[32], uint32_t add){ uint32_t carry = add; for(int i=
31;i>=0 && carry; --i){ uint32_t vv = v[i] + (carry & 0xFFu); v[i] = (uint8_t)(vv & 0xFFu)
; carry = (carry >> 8) + (vv >> 8); } }

// hex helper for debug
static void bin2hex(const uint8_t *in, size_t len, char *out){ static const char HEX[] = "
0123456789abcdef"; for(size_t i=0;i<len;i++){ out[i*2] = HEX[(in[i]>>4)&0xF]; out[i*2+1] =
 HEX[in[i]&0xF]; } out[len*2]=0; }

// === async logger queue ===
typedef struct log_node { char *line; struct log_node *next; } log_node_t;

typedef struct {
    log_node_t *head;
    log_node_t *tail;
    pthread_mutex_t lock;
    pthread_cond_t  cond;
    int closed;
    FILE *outfile;
    char *logbuf; /* owned buffer for setvbuf, freed on close */
} logger_t;

static void logger_init(logger_t *L, FILE *outfile){
    L->head = L->tail = NULL;
    pthread_mutex_init(&L->lock,NULL);
    pthread_cond_init(&L->cond,NULL);
    L->closed = 0;
    L->outfile = outfile;

    /* Use a 64KB buffer for the logger thread to improve throughput. */
    L->logbuf = malloc(64*1024);
    if(L->logbuf) setvbuf(outfile, L->logbuf, _IOFBF, 64*1024);
}

static void logger_push(logger_t *L, char *s){
    log_node_t *n = malloc(sizeof(*n));
    n->line = s;
    n->next = NULL;

    pthread_mutex_lock(&L->lock);
    if(L->tail) L->tail->next = n; else L->head = n;
    L->tail = n;
    pthread_cond_signal(&L->cond);
    pthread_mutex_unlock(&L->lock);
}

static char *logger_pop_blocking(logger_t *L){
    pthread_mutex_lock(&L->lock);
    while(!L->head && !L->closed) pthread_cond_wait(&L->cond, &L->lock);
    if(!L->head){ pthread_mutex_unlock(&L->lock); return NULL; }
    log_node_t *n = L->head;
    L->head = n->next;
    if(!L->head) L->tail = NULL;
    pthread_mutex_unlock(&L->lock);

    char *s = n->line;
    free(n);
    return s;
}

static void logger_close(logger_t *L){
    pthread_mutex_lock(&L->lock);
    L->closed = 1;
    pthread_cond_broadcast(&L->cond);
    pthread_mutex_unlock(&L->lock);
    if(L->logbuf){ free(L->logbuf); L->logbuf = NULL; }
}

static void *logger_thread_fn(void *arg){
    logger_t *L = (logger_t *)arg;
    while(1){
        char *s = logger_pop_blocking(L);
        if(!s){
            if(L->closed) break;
            continue;
        }
        fputs(s, L->outfile);
        fflush(L->outfile);
        free(s);
    }
    return NULL;
}


// ------------------------------------------------------------------
// === PRECOMPUTE WINDOW TABLE ===
/* align precomputed table for cache/SIMD friendliness */
static secp256k1_pubkey g_precomp[WINDOW] __attribute__((aligned(64)));

static void precompute_table(secp256k1_context *ctx){
    for(uint32_t i=1;i<WINDOW;i++){
        uint8_t sk[32]; memset(sk,0,32);
        sk[31] = (uint8_t)(i & 0xFF);
        sk[30] = (uint8_t)((i >> 8) & 0xFF);
        sk[29] = (uint8_t)((i >> 16) & 0xFF);
        sk[28] = (uint8_t)((i >> 24) & 0xFF);
        if(!secp256k1_ec_pubkey_create(ctx, &g_precomp[i], sk)){
            fprintf(stderr,"[ERROR] precompute ec_pubkey_create failed for i=%u\n", i);
            exit(1);
        }
    }
    memset(&g_precomp[0],0,sizeof(g_precomp[0]));
    fprintf(stderr,"[INFO] precomputed table window=%d entries\n", WINDOW);
}

// debug trace for first DEBUG_N keys in batch
static void debug_trace_key(uint32_t idx, const uint8_t priv_found[32], const uint8_t *pub
33, const uint8_t sha32[32], const uint8_t rip20[20], const uint8_t payload25[25], const c
har *addr){
#if DEBUG_N > 0
    if(idx >= DEBUG_N) return;
    char hex[256];
    bin2hex(priv_found,32,hex); fprintf(stderr,"[DEBUG] priv=%s\n",hex);
    bin2hex(pub33,33,hex); fprintf(stderr,"[DEBUG] pub=%s\n",hex);
    bin2hex(sha32,32,hex); fprintf(stderr,"[DEBUG] sha256=%s\n",hex);
    bin2hex(rip20,20,hex); fprintf(stderr,"[DEBUG] ripemd160=%s\n",hex);
    bin2hex(payload25,25,hex); fprintf(stderr,"[DEBUG] payload25=%s\n",hex);
    fprintf(stderr,"[DEBUG] addr=%s\n",addr);
#endif
}

// ------------------------------------------------------------------

// === worker args ===
typedef struct { int tid; secp256k1_context *ctx; uint8_t start_priv[32]; uint8_t end_priv
[32]; uint32_t batch; uint64_t total_keys_target; const char *prefix; size_t prefix_len; l
ogger_t *logger; } worker_arg_t;

// monitor args
typedef struct { uint32_t interval_s; uint64_t total_keys_target; } monitor_arg_t;


// xorshift128+ PRNG (per-thread)
static inline uint64_t xorshift128p_next(uint64_t *s0, uint64_t *s1) {
    uint64_t s1_local = *s0;
    uint64_t s0_local = *s1;
    uint64_t result = s0_local + s1_local;
    *s0 = s0_local;
    s1_local ^= s1_local << 23;
    *s1 = s1_local ^ s0_local ^ (s1_local >> 17) ^ (s0_local >> 26);
    return result + *s1;
}

// === worker ===
static void *worker_fn(void *arg){
    worker_arg_t *wa = (worker_arg_t*)arg;
    secp256k1_context *ctx = wa->ctx;
    uint32_t W = WINDOW;
    uint32_t B = wa->batch;
    if(B == 0) B = 1024;
    if(B > BATCH_MAX) B = BATCH_MAX;

    uint8_t *pubs = NULL;
    uint8_t *sha_out = NULL;
    uint8_t *rip_out = NULL;
    if(posix_memalign((void**)&pubs, 64, (size_t)B * 33) != 0) pubs = NULL;
    if(posix_memalign((void**)&sha_out, 64, (size_t)B * 32) != 0) sha_out = NULL;
    if(posix_memalign((void**)&rip_out, 64, (size_t)B * 20) != 0) rip_out = NULL;
    if(!pubs || !sha_out || !rip_out){ free(pubs); free(sha_out); free(rip_out); return NU
LL; }

    uint8_t range[32];
    uint32_t borrow = 0;
    for(int i=31;i>=0;i--){
        uint32_t s = wa->start_priv[i];
        uint32_t e = wa->end_priv[i];
        uint32_t r = e - s - borrow;
        borrow = (e < s + borrow) ? 1 : 0;
        range[i] = (uint8_t)r;
    }

    uint64_t local_keys = 0;
    uint64_t local_found = 0;
    const secp256k1_pubkey *comb[2];
    logger_t *L = wa->logger;

    // seed PRNG once per thread
    uint64_t s0 = (uint64_t)time(NULL) ^ (uintptr_t)pthread_self();
    uint64_t s1 = s0 ^ 0x9e3779b97f4a7c15ULL;
    uint8_t seedbuf[16];
    if(getrandom(seedbuf, sizeof(seedbuf), 0) == (ssize_t)sizeof(seedbuf)){
        memcpy(&s0, seedbuf, 8);
        memcpy(&s1, seedbuf+8, 8);
    }

    while(!stop_requested){
        uint8_t priv_base[32];

        // --- generate random priv_base in [start, end] using xorshift128+ ---
        uint8_t rnd[32];
        for(int k=0;k<4;k++){
            uint64_t v = xorshift128p_next(&s0,&s1);
            memcpy(rnd + k*8, &v, 8);
        }

        // random number scaled to range
        uint32_t carry = 0;
        for(int i=31;i>=0;i--){
            uint32_t val = ((uint16_t)rnd[i] * (uint16_t)range[i]) / 256u + carry;
            priv_base[i] = (uint8_t)(val & 0xFF);
            carry = val >> 8;
        }

        // add start_priv
        carry = 0;
        for(int i=31;i>=0;i--){
            uint32_t val = priv_base[i] + wa->start_priv[i] + carry;
            priv_base[i] = (uint8_t)(val & 0xFF);
            carry = val >> 8;
        }

        // --- produce pubs using windowed precompute ---
        for(uint32_t blk=0; blk<B; blk+=W){
            uint8_t block_priv[32];
            memcpy(block_priv, priv_base, 32);
            be32_add(block_priv, blk);

            secp256k1_pubkey base_pub;
            if(!secp256k1_ec_pubkey_create(ctx, &base_pub, block_priv)){
                for(uint32_t t=0;t<W && (blk+t)<B;t++)
                    memset(pubs + (size_t)(blk+t)*33,0,33);
                continue;
            }

            for(uint32_t i=0;i<W && (blk+i)<B;i++){
                secp256k1_pubkey outpub;
                if(i==0) outpub = base_pub;
                else {
                    comb[0]=&base_pub; comb[1]=&g_precomp[i];
                    if(!secp256k1_ec_pubkey_combine(ctx,&outpub,comb,2))
                        outpub = base_pub;
                }
                size_t outlen = 33;
                secp256k1_ec_pubkey_serialize(ctx,pubs + (size_t)(blk+i)*33,&outlen,&outpu
b,SECP256K1_EC_COMPRESSED);
            }
        }

        // --- hash batch, check prefix, log found ---
        for(uint32_t i=0;i<B;i++){
            SHA256(pubs + (size_t)i*33,33,sha_out + (size_t)i*32);
            RIPEMD160(sha_out + (size_t)i*32,32,rip_out + (size_t)i*20);

            uint8_t payload25[25];
            payload25[0] = 0x00;
            memcpy(payload25+1,rip_out + (size_t)i*20,20);
            uint8_t tmp[32]; SHA256(payload25,21,tmp); SHA256(tmp,32,tmp);
            memcpy(payload25+21,tmp,4);

            if(!b58_prefix_match(payload25,wa->prefix,wa->prefix_len)){
                local_keys++; continue;
            }

            char addr[64];
            if(!b58_encode_full(payload25,25,addr,sizeof(addr))){
                local_keys++; continue;
            }

            uint8_t priv_found[32];
            memcpy(priv_found, priv_base, 32);
            be32_add(priv_found, i);

            debug_trace_key(i,priv_found,pubs + (size_t)i*33,sha_out + (size_t)i*32,rip_ou
t + (size_t)i*20,payload25,addr);

            char hexpriv[65]; static const char HEX[]="0123456789abcdef";
            for(int j=0;j<32;j++){ hexpriv[j*2] = HEX[(priv_found[j]>>4)&0xF]; hexpriv[j*2
+1]=HEX[priv_found[j]&0xF]; }
            hexpriv[64]=0;

            char linebuf[140];
            int n = snprintf(linebuf, sizeof(linebuf), "%s,%s\n", addr, hexpriv);
            if(n > 0){
                logger_push(L, strdup(linebuf));
            }

            local_found++; local_keys++;
        }

        if(local_keys){ atomic_fetch_add(&g_total_keys,local_keys); local_keys=0; }
        if(local_found){ atomic_fetch_add(&g_total_found,local_found); local_found=0; }

        if(wa->total_keys_target){
            uint64_t tot = atomic_load(&g_total_keys);
            if(tot>=wa->total_keys_target){ stop_requested=1; break; }
        }
    }

    free(pubs); free(sha_out); free(rip_out);
    return NULL;
}

// === monitor ===
static void *monitor_fn(void *arg){ monitor_arg_t *m = (monitor_arg_t*)arg; uint64_t start
 = (uint64_t)time(NULL); uint64_t last = 0; while(!stop_requested){ sleep(m->interval_s);
uint64_t total = atomic_load(&g_total_keys); uint64_t found = atomic_load(&g_total_found);
 uint64_t now = (uint64_t)time(NULL); double elapsed = (double)(now - start); double kps =
 (double)(total) / (elapsed>0?elapsed:1.0); fprintf(stderr, "[STAT] elapsed: %.0fs | Keys:
 %" PRIu64 " | Speed: %.2f keys/s | Found: %" PRIu64 "\n", elapsed, total, kps, found); la
st = total; } return NULL; }

// === main ===
int main(int argc, char **argv){
    int threads = 8; uint32_t batch = 1024; uint64_t total_keys = 10000000; const char *pr
efix = "1PWo3"; uint32_t interval = 2; const char *outfile = "found.csv"; const char *star
t_hex = DEF_START_HEX; const char *end_hex = DEF_END_HEX; int opt_verbose = 1;

    for(int i=1;i<argc;i++){
        if(strcmp(argv[i],"--threads")==0 && i+1<argc) threads = atoi(argv[++i]);
        else if(strcmp(argv[i],"--batch")==0 && i+1<argc) batch = (uint32_t)atoi(argv[++i]
);
        else if(strcmp(argv[i],"--keys")==0 && i+1<argc) total_keys = strtoull(argv[++i],N
ULL, 10);
        else if(strcmp(argv[i],"--prefix")==0 && i+1<argc) prefix = argv[++i];
        else if(strcmp(argv[i],"--interval")==0 && i+1<argc) interval = (uint32_t)atoi(arg
v[++i]);
        else if(strcmp(argv[i],"--outfile")==0 && i+1<argc) outfile = argv[++i];
        else if(strcmp(argv[i],"--start")==0 && i+1<argc) start_hex = argv[++i];
        else if(strcmp(argv[i],"--end")==0 && i+1<argc) end_hex = argv[++i];
        else if(strcmp(argv[i],"--silent")==0) opt_verbose = 0;
    }

    signal(SIGINT, handle_sigint);

    uint8_t start_priv[32], end_priv[32]; hexstr_to_bin32(start_hex, start_priv); hexstr_t
o_bin32(end_hex, end_priv);

    secp256k1_context *ctx = secp256k1_context_create(SECP256K1_CONTEXT_SIGN);
    if(!ctx){ fprintf(stderr,"secp256k1_context_create failed\n"); return 1; }

    // PRECOMPUTE TABLE
    precompute_table(ctx);

    FILE *fout = fopen(outfile, "a"); if(!fout){ perror("fopen"); secp256k1_context_destro
y(ctx); return 1; }
    logger_t L; logger_init(&L, fout); pthread_t logger_thr; pthread_create(&logger_thr, N
ULL, logger_thread_fn, &L);

    pthread_t *ths = malloc(sizeof(pthread_t) * threads); worker_arg_t *wargs = malloc(siz
eof(worker_arg_t) * threads);
    for(int t=0;t<threads;t++){
        wargs[t].tid = t; wargs[t].ctx = ctx; memcpy(wargs[t].start_priv, start_priv, 32);
 memcpy(wargs[t].end_priv, end_priv, 32);
        wargs[t].batch = batch; wargs[t].total_keys_target = total_keys; wargs[t].prefix =
 prefix; wargs[t].prefix_len = strlen(prefix); wargs[t].logger = &L;
        pthread_create(&ths[t], NULL, worker_fn, &wargs[t]);
    }

    monitor_arg_t marg = { .interval_s = interval, .total_keys_target = total_keys };
    pthread_t mon; if(opt_verbose) pthread_create(&mon, NULL, monitor_fn, &marg);

    for(int t=0;t<threads;t++) pthread_join(ths[t], NULL);

    logger_close(&L); pthread_join(logger_thr, NULL);
    if(opt_verbose) { stop_requested = 1; pthread_join(mon, NULL); }

    uint64_t total = atomic_load(&g_total_keys); uint64_t found = atomic_load(&g_total_fou
nd);
    fprintf(stderr, "=== FINAL ===\nTotal keys: %" PRIu64 "\nFound addresses: %" PRIu64 "\
n", total, found);

    fclose(fout); secp256k1_context_destroy(ctx); free(ths); free(wargs); return 0;
}
