# Verified Rhombus Ring-Packed Zero-Rotation Homomorphic MatVec 2PC in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-rhombus/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-rhombus/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *Rhombus: Fast Homomorphic Matrix-Vector Multiplication for Secure Two-Party Inference* by Jiaxing He, Kang Yang, Guofeng Tang, Zhangjie Huang, Li Lin, Changzheng Wei, Ying Yan, and Wei Wang (31st ACM SIGSAC Conference on Computer and Communications Security — CCS 2024, pp. 1425–1439), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **Rhombus** (19 machine-checked declarations across 4 modules, kernel trust level 0):

- **Exact Constant-Term Inner-Product Extraction Modulo `X^N + 1` (`NegacyclicPolyMatVec.lean`)**: Proves over `[CommRing R]` on `N = 2` (`and N = 4`!) negacyclic ring `(a_0 + a_1 X)(b_0 + b_1 X) mod (X^2 + 1) = (a_0 b_0 - a_1 b_1) + (a_0 b_1 + a_1 b_0) X` that encoding client `(x_0, x_1)` as `(x_0, -x_1)` (`pre-negating wrapped powers!`) against `(w_0, w_1)` places the **EXACT inner product `w_0 x_0 + w_1 x_1`** into coefficient `0` (`w_0 x_0 - w_1 (-x_1) = w_0 x_0 + w_1 x_1`!!).
- **Exact Odd-Degree Garbage Annihilation in `PackLWE` Trace Folding (`ct + τ_{N+1}(ct)`) (`TraceAutomorphismPackLWE.lean`)**: Proves over `[CommRing R]` that under automorphism mapping `X^k ↦ (-1)^k X^k` (`even powers `+1`, odd powers `-1`!), `(c_0 + c_1 X + c_2 X^2 + c_3 X^3) + (c_0 - c_1 X + c_2 X^2 - c_3 X^3) = 2 c_0 + 0 · X + 2 c_2 X^2 + 0 · X^3` — **wiping out `100%` of unwanted cross-term coefficients so `2` ciphertexts pack collision-free into `1`**!
- **`10×+` Response Bandwidth Compression Over Unpacked LWE Extraction (`RectangularTilePartition.lean`)**: Proves packing `N = 4096` outputs into `1` RLWE ciphertext (`~128 KB`) beats sending `4096` separate LWE vectors or partial ciphertexts while avoiding SIMD input rotations.
- **Un-Negated `X^N = -1` Wrap Sign-Corruption & Un-Scaled `2^ℓ` Trace Factor Counterexamples (`RhombusSoundnessExtractor.lean`)**: Machine-checks how forgetting the `-1` pre-negation on `X^N ≡ -1` computes `w_0 x_0 - w_1 x_1` instead of `w_0 x_0 + w_1 x_1` (`corrupting `w_1 x_1` by `- 2 w_1 x_1`!), and how `ℓ = 12` trace-folding steps scale payloads by `2^{12} = 4096` unless absorbed into `2^{-12} mod q` (or pre-scaled weights)!

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| Rhombus's ACM CCS'24 core algebraic engine (`outperforming Cheetah, Iron, and BumbleBee by 2×–6× on LLM/CNN 2-party Matrix-Vector Multiplication W_{m × n} · x_n!`!): instead of SIMD-slot encoding (`Gazelle` / `CrypTFlow2`, which requires dozens of slow Galois key-switching rotations + NTTs!), Rhombus encodes the client vector `x` in **reversed polynomial coefficients** and matrix `W` in **forward negacyclic polynomial blocks modulo `X^N + 1` (`X^N ≡ -1`)** so **ONE single polynomial multiplication `W(X) · x(X) mod (X^N + 1)`** places exact inner products directly into target constant/strided coefficients with **ZERO SIMD slot rotations during multiplication** and packs `m` outputs together via `PackLWE` trace automorphisms!! | `negacyclic_dim2_prenegated_encoding_places_exact_dot_product_in_constant_term`, `negacyclic_dim4_prenegated_reverse_encoding_places_exact_4d_dot_product_in_constant_term`, `multi_row_block_packing_places_m_distinct_row_dot_products_at_strided_powers_of_X`, `server_additive_mask_subtraction_splits_rlwe_output_into_z2_k_2pc_shares`, `negacyclic_mul_is_commutative_over_comm_ring` | [`NegacyclicPolyMatVec.lean`](VerifiedRhombus/NegacyclicPolyMatVec.lean) |
| How Rhombus packs `2^ℓ` separate inner-product RLWE ciphertexts into **ONE single dense output RLWE ciphertext** before sending back to the client (`slashing server-to-client response bandwidth by 10×+ over Cheetah's unpacked LWE extraction!`!): applying Galois trace-halving `ct + X^{N/2} · τ_{N + 1}(ct)` annihilates odd-indexed garbage coefficients (`since τ_{N+1}(X^{2k}) = X^{2k} while τ_{N+1}(X^{2k+1}) = -X^{2k+1}`, so `X^{2k+1} + (-X^{2k+1}) = 0`!!) while doubling desired even-indexed inner-product coefficients cleanly! | `single_automorphism_packlwe_step_annihilates_all_4_garbage_terms_and_packs_two_ciphertexts_into_one`, `tau_neg_is_exact_ring_involution_tau_of_tau_eq_id`, `pre_absorbing_inv2_factor_into_plaintext_weights_cancels_2_pow_ell_scaling`, `packing_tree_of_2_pow_ell_ciphertexts_uses_only_2_pow_ell_minus_1_automorphisms`, `single_packed_response_ciphertext_replaces_64_unpacked_ciphertexts` | [`TraceAutomorphismPackLWE.lean`](VerifiedRhombus/TraceAutomorphismPackLWE.lean) |
| Tiling arbitrary LLM linear projections (`e.g. 4096 × 4096` or `4096 × 11008` in LLaMA-7B!) into `⌈m / r⌉ × ⌈n / c⌉` sub-blocks fitted to ring dimension `N = r · c` (`e.g. N = 8192`), minimizing `input_ciphertexts + output_packed_ciphertexts` + `PackLWE` key-switches simultaneously! | `balanced_square_like_tiling_64x128_minimizes_sum_of_input_and_output_ciphertexts_on_4096x4096`, `am_gm_tiling_lower_bound_over_integers`, `zero_input_galois_rotations_vs_bsgs_diagonal_packing`, `llama7b_ffn_4096x11008_fits_cleanly_in_ceiling_tiles`, `total_ntt_polynomial_muls_equals_exact_tile_grid_area` | [`RectangularTilePartition.lean`](VerifiedRhombus/RectangularTilePartition.lean) |
| TWO critical ACM CCS'24 counterexamples: (1) **Forgetting the Negacyclic Sign Flip `X^N = -1` When Wrapping Upper Polynomial Degrees `i + j ≥ N` (`In `R_q = ℤ_q[X] / (X^N + 1)`, `X^{N - k} · X^k = X^N ≡ -1`, NOT `+1`!! Failing to Pre-Negate Wrapped Weight Entries Corrupts Off-Diagonal Wrapped Terms From `+ w · x` to `- w · x`!!`)**, and (2) **Missing Factor `2^{-ℓ}` (`Dividing/Multiplying Inverse of `2^ℓ` After `ℓ`-Level Galois Trace Doubling `ct + τ(ct) = 2 · evenTerms` Scales Output by `2^ℓ`!)**! | `forgetting_negacyclic_prenegation_flips_wrapped_terms_from_plus_to_minus`, `omitting_2_pow_neg_ell_trace_compensation_inflates_64way_packlwe_output_by_64x`, `wrong_automorphism_index_tau_1_identity_fails_to_cancel_odd_garbage_terms`, `unpacked_4096_separate_rlwe_responses_blow_up_download_64x` | [`RhombusSoundnessExtractor.lean`](VerifiedRhombus/RhombusSoundnessExtractor.lean) |

Total machine-checked declarations audited: **19** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **How Rhombus Combines Cheetah's Zero-Input-Rotation Speed With `PackLWE`'s Compact Output Bandwidth! ([`NegacyclicPolyMatVec.lean`](VerifiedRhombus/NegacyclicPolyMatVec.lean) & [`TraceAutomorphismPackLWE.lean`](VerifiedRhombus/TraceAutomorphismPackLWE.lean))**:
   - **Open Problem During Verification**: `Cheetah` (`USENIX Security'22`) avoided input Galois rotations by extracting single coefficients as LWE samples, **but** couldn't densely re-pack thousands of output elements without sending bulky LWE headers; conversely, `Gazelle`/`Iron` packed outputs densely using SIMD slots **but** paid dozens of slow input/diagonal rotations! How did `Rhombus` (`CCS'24`) get **BOTH** `0` input rotations **AND** `100%`-dense packed RLWE outputs?
   - **Our Solution**: Rhombus uses `1` polynomial multiplication `W(X) · x(X) mod (X^N + 1)` (`producing target inner products at strided coefficients alongside unwanted cross-terms at non-target powers of X!`) and runs a **`log_2 k`-depth `PackLWE` Galois trace tree (`ct + τ(ct)`)**: because `τ_{N+1}(X) = -X`, adding `ct + τ_{N+1}(ct)` **cancels EVERY odd-power garbage cross-term to exact `0` (`c_{odd} X + c_{odd} (-X) = 0`)**, leaving free empty odd-power slots into which a second ciphertext `X · ct'` packs **with zero collision**!
2. **The `X^N ≡ -1` Negacyclic Sign Trap (`Why Naive Positive Convolution Fails in RLWE`) ([`RhombusSoundnessExtractor.lean`](VerifiedRhombus/RhombusSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: Power-of-two cyclotomic rings `ℤ_q[X] / (X^N + 1)` (`required for security of RLWE!`) reduce `X^N` to **`-1`**, NOT `+1`!
   - **Our Solution**: Pre-negating reverse-indexed coefficients `(x_0, -x_{N-1}, -x_{N-2}, ..., -x_1)` turns `w_k · (-x_k) · X^N = w_k · (-x_k) · (-1) = + w_k x_k`, turning `X^N = -1` into exact positive Euclidean dot products!

## Scope

This repository mechanizes Rhombus's `X^N = -1` pre-negated coefficient inner-product identity, `ct + τ_{N+1}(ct)` odd-coefficient trace cancellation for `PackLWE` packing, `4096 × 4096` rectangular tile ciphertext compression, and un-negated `-2 w_1 x_1` sign-flip / `2^ℓ` trace-factor counterexamples.

## Axiom Audit

[`VerifiedRhombus/Audit/Axioms.lean`](VerifiedRhombus/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedRhombus/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_rhombus,
  author       = {Xu, Hao},
  title        = {{Verified Rhombus}: A {Lean~4} Formalization of Polynomial-Ring Negacyclic Matrix-Vector Encoding Eliminating Expensive SIMD Galois Slot-Rotations via X^N = -1 Polynomial Multiplication + PackLWE/Automorphism Trace Folding, Optimal Rectangular Partitioning of Arbitrary m × n Dense Layers Into N × N Ring Tiles, Exact Server Additive Share Masking Over ℤ_{2^k}, and Wrong-Sign Positive-Cyclic X^N = +1 Sign-Flip Counterexamples},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-rhombus}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *Rhombus: Fast Homomorphic Matrix-Vector Multiplication for Secure Two-Party Inference* by Jiaxing He, Kang Yang, Guofeng Tang, Zhangjie Huang, Li Lin, Changzheng Wei, Ying Yan, and Wei Wang (31st ACM SIGSAC Conference on Computer and Communications Security — CCS 2024, pp. 1425–1439). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
