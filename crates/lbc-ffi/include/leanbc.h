#ifndef LEANBC_H
#define LEANBC_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

typedef struct LbcSession LbcSession;

typedef struct {
    uint32_t status;              /* 0 = OK, 1 = format error, 2 = kernel error, 3 = null ptr */
    uint32_t decls_verified;
    uint32_t axioms_count;
    uint32_t defs_count;
    uint32_t theorems_count;
    uint32_t inductives_count;
    uint32_t unsafe_count;
    uint32_t sorry_tainted_count;
    uint64_t bytecode_calls;
    uint64_t bytecode_steps;
    uint64_t nat_fast_ops;
    uint64_t rec_reductions;
    uint64_t exprs_pruned;
    uint64_t perm_whnf_hits;
    uint64_t co_unfold_hits;
    uint64_t horizon_melts;
} LbcVerifyResult;

/* DeclDigest::flags bit definitions (matches lbc_analyze::decl_flags). */
#define LBC_DECL_IS_THEOREM       (1u << 0)
#define LBC_DECL_IS_AXIOM         (1u << 1)
#define LBC_DECL_IS_CUSTOM_AXIOM  (1u << 2)
#define LBC_DECL_USES_STD_AXIOM   (1u << 3)
#define LBC_DECL_USES_CUSTOM_AXIOM (1u << 4)
#define LBC_DECL_USES_SORRY       (1u << 5)
#define LBC_DECL_UNUSED_PROOF_HYP (1u << 6)
#define LBC_DECL_IS_REFUTATION    (1u << 7)
#define LBC_DECL_TRIVIAL_DEF_BODY (1u << 8)

typedef struct {
    uint32_t const_id;
    uint16_t flags;
    uint16_t _pad;
    uint32_t dag_nodes;
    uint32_t _reserved;           /* Explicit 4-byte slot (always 0) aligning taint_words to offset 16 */
    uint64_t taint_words[4];
} LbcDeclDigestFfi;

#ifdef __cplusplus
static_assert(sizeof(LbcDeclDigestFfi) == 48, "LbcDeclDigestFfi must be 48 bytes");
static_assert(offsetof(LbcDeclDigestFfi, taint_words) == 16, "taint_words must be at offset 16");
#else
_Static_assert(sizeof(LbcDeclDigestFfi) == 48, "LbcDeclDigestFfi must be 48 bytes");
_Static_assert(offsetof(LbcDeclDigestFfi, taint_words) == 16, "taint_words must be at offset 16");
#endif

/* One-shot in-memory streaming verification & analysis. */
uint32_t lbc_verify_bundle(const uint8_t *ptr, size_t len, LbcVerifyResult *out);

/* Reusable zero-cache-realloc verification workspace across multiple bundles. */
LbcSession *lbc_session_new(void);
/* A nonzero status clears all digests, including those from previous calls. */
uint32_t lbc_session_verify_lbc(LbcSession *session, const uint8_t *ptr, size_t len, LbcVerifyResult *out);
uint32_t lbc_session_digest_count(const LbcSession *session);
/* Copy digest for const_id into *out.
 * Returns: 0 = ok, 1 = no digest / out of range, 2 = analysis compiled out, -1 = null pointer. */
int32_t lbc_session_get_digest(const LbcSession *session, uint32_t const_id, LbcDeclDigestFfi *out);
void lbc_session_free(LbcSession *session);

#ifdef __cplusplus
}
#endif

#endif /* LEANBC_H */
