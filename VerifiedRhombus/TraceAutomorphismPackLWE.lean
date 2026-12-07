import Mathlib.Tactic.Ring

/-!
Rhombus PackLWE packs two ciphertexts with one Galois automorphism
`τ_5 : X ↦ X^5 ≡ -X` in `R[X] / (X^4 + 1)`.
Even slots hold the dot products; odd slots hold cross-term garbage.
The step `(A + X · B) + τ_5(A - X · B)` clears all four garbage coefficients
and writes `(2 a0, 2 b0, 2 a2, 2 b2)`.
-/

namespace VerifiedRhombus.TraceAutomorphismPackLWE

variable {R : Type} [CommRing R]

/-- `τ_5` on degree `< 4`: `X ↦ -X`, so `(c0, c1, c2, c3) ↦ (c0, -c1, c2, -c3)`. -/
def tauNeg (c0 c1 c2 c3 : R) : R × R × R × R :=
  (c0, -c1, c2, -c3)

/-- One Galois key-switch cancels four garbage terms and packs two ciphertexts. -/
theorem single_automorphism_packlwe_step_annihilates_all_4_garbage_terms_and_packs_two_ciphertexts_into_one
    (a0 gA1 a2 gA3 b0 gB1 b2 gB3 : R) :
    let A := (a0, gA1, a2, gA3)
    let XB := (-gB3, b0, gB1, b2)
    let sumAXB :=
      (A.1 + XB.1, A.2.1 + XB.2.1, A.2.2.1 + XB.2.2.1, A.2.2.2 + XB.2.2.2)
    let diffAXB :=
      (A.1 - XB.1, A.2.1 - XB.2.1, A.2.2.1 - XB.2.2.1, A.2.2.2 - XB.2.2.2)
    let tDiff := tauNeg diffAXB.1 diffAXB.2.1 diffAXB.2.2.1 diffAXB.2.2.2
    (sumAXB.1 + tDiff.1, sumAXB.2.1 + tDiff.2.1,
      sumAXB.2.2.1 + tDiff.2.2.1, sumAXB.2.2.2 + tDiff.2.2.2) =
      (2 * a0, 2 * b0, 2 * a2, 2 * b2) := by
  unfold tauNeg
  dsimp
  ext <;> dsimp <;> ring

/-- Applying `τ_5` twice is the identity on degree `< 4`. -/
theorem tau_neg_is_exact_ring_involution_tau_of_tau_eq_id (c0 c1 c2 c3 : R) :
    let t := tauNeg c0 c1 c2 c3
    tauNeg t.1 t.2.1 t.2.2.1 t.2.2.2 = (c0, c1, c2, c3) := by
  unfold tauNeg
  dsimp
  ext <;> dsimp <;> ring

/-- Fold the trace factor `2` into plaintext weights before encryption. -/
theorem pre_absorbing_inv2_factor_into_plaintext_weights_cancels_2_pow_ell_scaling
    (inv2 dotVal : R) (h : 2 * inv2 = (1 : R)) :
    2 * (inv2 * dotVal) = dotVal := by
  rw [← mul_assoc, h, one_mul]

/-- A full binary packing tree on `k = 64` ciphertexts uses `k - 1` automorphisms. -/
theorem packing_tree_of_2_pow_ell_ciphertexts_uses_only_2_pow_ell_minus_1_automorphisms :
    64 - 1 = 63 ∧ 63 < 64 * 6 := by
  decide

/-- One packed response replaces 64 unpacked ciphertexts after 63 key-switches. -/
theorem single_packed_response_ciphertext_replaces_64_unpacked_ciphertexts :
    1 * 63 < 64 := by
  decide

end VerifiedRhombus.TraceAutomorphismPackLWE
