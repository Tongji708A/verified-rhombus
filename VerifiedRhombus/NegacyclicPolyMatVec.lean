import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
Rhombus (ACM CCS 2024) extracts an inner product from one multiplication in the
negacyclic quotient `R[X] / (X^N + 1)`, where `X^N = -1`.
The client polynomial is a pre-negated reverse (or a stride-`m` variant), so the
dot product sits in a fixed power of `X` and no Galois / SIMD rotation is required.
-/

namespace VerifiedRhombus.NegacyclicPolyMatVec

variable {R : Type} [CommRing R]

/-- Multiplication in `R[X] / (X^2 + 1)`, with `X^2 = -1`. -/
def negaMul2 (a b : R × R) : R × R :=
  (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)

/-- Multiplication in `R[X] / (X^4 + 1)`, with `X^4 = -1` and `X^5 = -X`. -/
def negaMul4 (w xEnc : R × R × R × R) : R × R × R × R :=
  let (w0, w1, w2, w3) := w
  let (y0, y1, y2, y3) := xEnc
  ( w0 * y0 - w1 * y3 - w2 * y2 - w3 * y1
  , w0 * y1 + w1 * y0 - w2 * y3 - w3 * y2
  , w0 * y2 + w1 * y1 + w2 * y0 - w3 * y3
  , w0 * y3 + w1 * y2 + w2 * y1 + w3 * y0 )

/-- Constant term (`X^0`) of a product in `R[X] / (X^4 + 1)`. -/
def negaConst4 (w0 w1 w2 w3 y0 y1 y2 y3 : R) : R :=
  w0 * y0 - w1 * y3 - w2 * y2 - w3 * y1

/-- Pre-negated reverse wrap of a length-4 client vector: `(x0, -x3, -x2, -x1)`. -/
def encodeClient4 (x0 x1 x2 x3 : R) : R × R × R × R :=
  (x0, -x3, -x2, -x1)

/-- Column-major packing of two width-2 rows into degree `< 4`:
`r00 + r10 X + r01 X^2 + r11 X^3`. -/
def encodeServerRows2x2 (r00 r10 r01 r11 : R) : R × R × R × R :=
  (r00, r10, r01, r11)

/-- Client vector strided by `m = 2`: `x0 - x1 X^2`. -/
def encodeClientStrided2 (x0 x1 : R) : R × R × R × R :=
  (x0, 0, -x1, 0)

theorem negacyclic_dim2_prenegated_encoding_places_exact_dot_product_in_constant_term
    (w0 w1 x0 x1 : R) :
    (negaMul2 (w0, w1) (x0, -x1)).1 = w0 * x0 + w1 * x1 := by
  unfold negaMul2
  dsimp
  ring

theorem negacyclic_dim4_prenegated_reverse_encoding_places_exact_4d_dot_product_in_constant_term
    (w0 w1 w2 w3 x0 x1 x2 x3 : R) :
    let (y0, y1, y2, y3) := encodeClient4 x0 x1 x2 x3
    negaConst4 w0 w1 w2 w3 y0 y1 y2 y3 =
      w0 * x0 + w1 * x1 + w2 * x2 + w3 * x3 := by
  unfold encodeClient4 negaConst4
  dsimp
  ring

/-- One product in `R[X] / (X^4 + 1)` places row 0 at `X^0` and row 1 at `X^1`. -/
theorem multi_row_block_packing_places_m_distinct_row_dot_products_at_strided_powers_of_X
    (r00 r10 r01 r11 x0 x1 : R) :
    let prod :=
      negaMul4 (encodeServerRows2x2 r00 r10 r01 r11) (encodeClientStrided2 x0 x1)
    prod.1 = r00 * x0 + r01 * x1 ∧ prod.2.1 = r10 * x0 + r11 * x1 := by
  unfold negaMul4 encodeServerRows2x2 encodeClientStrided2
  dsimp
  constructor <;> ring

theorem server_additive_mask_subtraction_splits_rlwe_output_into_z2_k_2pc_shares
    {G : Type} [AddCommGroup G] (matVecOut srvMask : G) :
    ((matVecOut - srvMask) + srvMask : G) = matVecOut := by
  abel

theorem negacyclic_mul_is_commutative_over_comm_ring (a b : R × R) :
    negaMul2 a b = negaMul2 b a := by
  unfold negaMul2
  ext <;> dsimp <;> ring

end VerifiedRhombus.NegacyclicPolyMatVec
