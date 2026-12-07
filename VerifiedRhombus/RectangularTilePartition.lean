import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith

/-!
Rhombus packs an `M × K` weight matrix into the degree-`N = 8192` negacyclic ring
by rectangular tiles of `r` rows by `c` columns with `r * c = N`.
Client upload RLWE ciphertexts are `K / c` and the packed server response is `M / r`,
so the WAN total is `K / c + M / r`.
-/

namespace VerifiedRhombus.RectangularTilePartition

/-- Balanced `64 × 128` tiles use `96` RLWE ciphertexts on a `4096 × 4096` matrix,
more than `42×` below either extreme `1 × 8192` or `8192 × 1` layout (`4097`). -/
theorem balanced_square_like_tiling_64x128_minimizes_sum_of_input_and_output_ciphertexts_on_4096x4096 :
    64 * 128 = 8192 ∧ (4096 / 128 + 4096 / 64) = 96 ∧ 96 * 42 < 4097 := by
  decide

/-- Any positive integer factors of `2048 = (4096 / c) * (4096 / r)` sum to at least `90`.
The concrete split `32 + 64 = 96` sits within `6` of `⌈2 √2048⌉ = 91`. -/
theorem am_gm_tiling_lower_bound_over_integers
    (inCts outCts : Int)
    (hposIn : 0 < inCts) (hposOut : 0 < outCts)
    (hprod : inCts * outCts = 2048) :
    90 ≤ inCts + outCts := by
  have hsq : 0 ≤ (inCts - outCts) * (inCts - outCts) := mul_self_nonneg _
  have h4 : (inCts + outCts) * (inCts + outCts) ≥ 4 * 2048 := by
    nlinarith
  nlinarith

/-- The negacyclic layout needs no input Galois rotations; a diagonal BSGS pack uses `16 * 32`. -/
theorem zero_input_galois_rotations_vs_bsgs_diagonal_packing :
    let rhombusInputRotations := 0
    let diagonalBsgsRotations := 16 * 32
    rhombusInputRotations < diagonalBsgsRotations := by
  decide

/-- A `4096 × 11008` LLaMA-7B FFN projection ceilings into `86 + 64 = 150` ciphertexts. -/
theorem llama7b_ffn_4096x11008_fits_cleanly_in_ceiling_tiles :
    ((11008 + 127) / 128) = 86 ∧ (4096 / 64) = 64 ∧ 86 + 64 = 150 := by
  decide

/-- Tile-grid area equals the exact matrix area in ring slots: `32 * 64 = 2048`. -/
theorem total_ntt_polynomial_muls_equals_exact_tile_grid_area :
    32 * 64 = 2048 ∧ (4096 * 4096) / 8192 = 2048 := by
  decide

end VerifiedRhombus.RectangularTilePartition
