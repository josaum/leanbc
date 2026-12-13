#include <stdio.h>
#include <stdlib.h>
#include "../crates/lbc-ffi/include/leanbc.h"

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "usage: %s <file.lbc>\n", argv[0]);
        return 2;
    }
    FILE *f = fopen(argv[1], "rb");
    if (!f) {
        perror("fopen");
        return 2;
    }
    fseek(f, 0, SEEK_END);
    long sz = ftell(f);
    rewind(f);
    uint8_t *buf = (uint8_t *)malloc((size_t)sz);
    if (!buf || fread(buf, 1, (size_t)sz, f) != (size_t)sz) {
        fprintf(stderr, "read failed\n");
        fclose(f);
        free(buf);
        return 2;
    }
    fclose(f);

    /* Verify NULL session error paths before allocating a real session. */
    LbcVerifyResult null_res = {0};
    LbcDeclDigestFfi null_d = {0};
    uint32_t null_verify_rc = lbc_session_verify_lbc(NULL, buf, (size_t)sz, &null_res);
    uint32_t null_count = lbc_session_digest_count(NULL);
    int32_t null_get_rc = lbc_session_get_digest(NULL, 0, &null_d);
    if (null_verify_rc != 3 || null_res.status != 3 || null_count != 0 || null_get_rc != -1) {
        fprintf(stderr, "NULL session check failed: verify=%u/%u count=%u get=%d\n",
                null_verify_rc, null_res.status, null_count, null_get_rc);
        free(buf);
        return 1;
    }

    LbcVerifyResult res = {0};
    LbcSession *sess = lbc_session_new();
    if (!sess) {
        fprintf(stderr, "lbc_session_new failed\n");
        free(buf);
        return 2;
    }
    uint32_t status = lbc_session_verify_lbc(sess, buf, (size_t)sz, &res);
    uint32_t digest_count = lbc_session_digest_count(sess);
    LbcDeclDigestFfi d0 = {0};
    int32_t d0_rc = lbc_session_get_digest(sess, 0, &d0);

    int ok = (status == 0 && d0_rc == 0 && digest_count > 0 && digest_count == res.decls_verified);

    int32_t null_out_rc = lbc_session_get_digest(sess, 0, NULL);
    LbcDeclDigestFfi d_last = {0};
    int32_t last_rc = digest_count > 0 ? lbc_session_get_digest(sess, digest_count - 1, &d_last) : -1;
    LbcDeclDigestFfi d_oob = {0};
    int32_t oob_rc = lbc_session_get_digest(sess, digest_count, &d_oob);
    if (null_out_rc != -1 || last_rc != 0 || oob_rc != 1) {
        fprintf(stderr, "digest bounds/null-out check failed: null_out=%d last=%d oob=%d\n",
                null_out_rc, last_rc, oob_rc);
        ok = 0;
    }

    uint32_t thm_with_dag = 0;
    uint32_t first_thm_id = 0;
    uint32_t first_thm_dag = 0;
    for (uint32_t i = 0; i < digest_count; ++i) {
        LbcDeclDigestFfi di = {0};
        if (lbc_session_get_digest(sess, i, &di) != 0) {
            fprintf(stderr, "missing digest at id %u\n", i);
            ok = 0;
            break;
        }
        if ((di.flags & LBC_DECL_IS_THEOREM) && di.dag_nodes > 0) {
            if (thm_with_dag == 0) {
                first_thm_id = i;
                first_thm_dag = di.dag_nodes;
            }
            thm_with_dag++;
        }
    }
    if (thm_with_dag == 0) {
        fprintf(stderr, "expected >=1 theorem digest with dag_nodes > 0\n");
        ok = 0;
    }

    /* A failed attempt invalidates all digests. The session remains usable. */
    if (lbc_session_verify_lbc(sess, NULL, 0, NULL) != 3 ||
        lbc_session_digest_count(sess) != 0 ||
        lbc_session_get_digest(sess, 0, &d_oob) != 1 ||
        lbc_session_verify_lbc(sess, buf, (size_t)sz, NULL) != 0 ||
        lbc_session_digest_count(sess) != digest_count) {
        fprintf(stderr, "session did not recover cleanly from null input\n");
        ok = 0;
    }

    lbc_session_free(sess);
    free(buf);

    printf("C ABI lbc_session_verify_lbc -> status=%u decls=%u (defs=%u thms=%u inds=%u axioms=%u unsafe=%u sorry_tainted=%u) vm_calls=%llu vm_steps=%llu nat_ops=%llu rec=%llu | pruned=%llu perm_hits=%llu co_unfold=%llu melts=%llu | digests=%u d0(rc=%d flags=0x%04x dag=%u taint0=0x%llx)\n",
           status, res.decls_verified, res.defs_count, res.theorems_count, res.inductives_count,
           res.axioms_count, res.unsafe_count, res.sorry_tainted_count,
           (unsigned long long)res.bytecode_calls,
           (unsigned long long)res.bytecode_steps,
           (unsigned long long)res.nat_fast_ops,
           (unsigned long long)res.rec_reductions,
           (unsigned long long)res.exprs_pruned,
           (unsigned long long)res.perm_whnf_hits,
           (unsigned long long)res.co_unfold_hits,
           (unsigned long long)res.horizon_melts,
           digest_count, d0_rc, d0.flags, d0.dag_nodes,
           (unsigned long long)d0.taint_words[0]);
    printf("C ABI theorem digests with dag_nodes>0: %u (first id=%u dag=%u, last id=%u flags=0x%04x)\n",
           thm_with_dag, first_thm_id, first_thm_dag,
           digest_count > 0 ? digest_count - 1 : 0, d_last.flags);
    if (ok) {
        printf("C ABI error paths: OK\n");
    }
    return ok ? 0 : 1;
}
