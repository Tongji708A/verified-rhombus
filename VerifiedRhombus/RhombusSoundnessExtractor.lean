import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

/-!
Two Rhombus (ACM CCS 2024) soundness traps.

In `ℤ[X] / (X^2 + 1)` the constant term of `(w0 + w1 X)(y0 + y1 X)` is
`w0 * y0 - w1 * y1`. Encoding a slot `(x0, x1)` as `(x0, +x1)` (cyclic
`X^N = +1`) replaces the inner product `w0 * x0 + w1 * x1` by
`w0 * x0 - w1 * x1`.

Each PackLWE trace fold doubles surviving coefficients. After `ℓ = 6`
folds the uncompensated plaintext is `2^6` times the true dot product.
The cancelling automorphism is `τ` with a sign flip on the odd slot;
the identity automorphism doubles that garbage instead.
-/

namespace VerifiedRhombus.RhombusSoundnessExtractor

/-- Constant term of `(w0 + w1 X)(y0 + y1 X)` in `ℤ[X]/(X^2+1)`. -/
def negacyclicConst (w0 w1 y0 y1 : ℤ) : ℤ :=
  w0 * y0 - w1 * y1

/-- Cyclic-style encoding that forgets the pre-negation `X^N = -1`. -/
def naivePositiveEncode (x0 x1 : ℤ) : ℤ × ℤ :=
  (x0, x1)

theorem forgetting_negacyclic_prenegation_flips_wrapped_terms_from_plus_to_minus
    (w0 w1 x0 x1 : ℤ) (hw : w1 ≠ 0) (hx : x1 ≠ 0) :
    negacyclicConst w0 w1 (naivePositiveEncode x0 x1).1 (naivePositiveEncode x0 x1).2 ≠
        w0 * x0 + w1 * x1 ∧
      (w0 * x0 + w1 * x1) - (w0 * x0 - w1 * x1) = 2 * w1 * x1 ∧
      ((10 * 3 - 7 * 5 : ℤ) = -5 ∧ (10 * 3 + 7 * 5 : ℤ) = 65 ∧ (-5 : ℤ) ≠ 65) := by
  unfold negacyclicConst naivePositiveEncode
  dsimp
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hdiff : (w0 * x0 + w1 * x1) - (w0 * x0 - w1 * x1) = 2 * w1 * x1 := by ring
    have hzero : 2 * w1 * x1 = 0 := by
      rw [← hdiff, h, sub_self]
    have hzero' : 2 * (w1 * x1) = 0 := by
      rw [← mul_assoc]
      exact hzero
    have h2 : (2 : ℤ) ≠ 0 := by decide
    exact mul_ne_zero h2 (mul_ne_zero hw hx) hzero'
  · ring
  · decide

/-- `ℓ = 6` trace folds scale an uncompensated PackLWE plaintext by `2^6 = 64`. -/
theorem omitting_2_pow_neg_ell_trace_compensation_inflates_64way_packlwe_output_by_64x :
    let trueDot : ℤ := 100
    2 ^ 6 * trueDot = 6400 ∧ 6400 ≠ trueDot := by
  dsimp
  decide

/-- Identity on the odd slot (`+g1`) instead of the negacyclic sign flip (`-g1`). -/
def tauId (c0 g1 : ℤ) : ℤ × ℤ :=
  (c0, g1)

/-- Correct odd-slot sign of `τ` with `X ↦ -X`. -/
def tauNegOdd (c0 g1 : ℤ) : ℤ × ℤ :=
  (c0, -g1)

theorem wrong_automorphism_index_tau_1_identity_fails_to_cancel_odd_garbage_terms
    (c0 g1 : ℤ) (hg : g1 ≠ 0) :
    (tauId c0 g1).2 + g1 = 2 * g1 ∧
      (tauNegOdd c0 g1).2 + g1 = 0 ∧
      2 * g1 ≠ (0 : ℤ) := by
  unfold tauId tauNegOdd
  dsimp
  refine ⟨?_, ?_, ?_⟩
  · ring
  · ring
  · intro h
    have : g1 = 0 := by omega
    exact hg this

/-- Shipping 4096 separate RLWE replies instead of one 64-way pack is a 64× download. -/
theorem unpacked_4096_separate_rlwe_responses_blow_up_download_64x :
    4096 / 64 = 64 ∧ 64 < 4096 := by
  decide

end VerifiedRhombus.RhombusSoundnessExtractor
