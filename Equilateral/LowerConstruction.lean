import Equilateral.LowerFace
import Equilateral.LowerRates
import Equilateral.LowerSuite
import Equilateral.LowerSolve
import Equilateral.LowerSupplement

/-!
# Scalar construction for the subquadratic range

First choose all analytic constants, then the base and the uniform size
bound. For each positive number of digits we can now choose the finite
fields, assign the scalar tables and solve all equations on a single cube.
Every channel comes with its physical projection.
-/

noncomputable section
namespace Equilateral.Lower

/-- Proposition 4.1. A single base B = 2^b works at every positive digit count. -/
theorem scalar_profiles {p : ℝ} (hp : 1 ≤ p) (hq : p < 2) :
    ∃ b M : ℕ, 0 < b ∧ 0 < M ∧
      ∀ J : ℕ, 1 ≤ J → Nonempty (ScalarStage p ((2 ^ b) ^ J) M) := by
  obtain ⟨K,hK⟩ := exists_constants hp hq
  have hε : K.ε ≤ 1 := K.εle.trans (by norm_num)
  obtain ⟨b,M,hb,_,hB⟩ := budgets_exist hp hq K.hC K.δpos K.δle K.εpos hε
  refine ⟨b, 2*K.L*M + M + 11, hb, by omega, ?_⟩
  intro J hJ
  let : NeZero J := ⟨by omega⟩
  obtain ⟨B⟩ := hB J
  obtain ⟨S⟩ := suite_exists B.a B.t B.m B.bits B.allocated
  let P : Plan p b M J := ⟨K,B,S⟩
  obtain ⟨T⟩ := P.core_exists hK
  obtain ⟨mask⟩ := Masks.exists_masks P.u_le P.odd
  obtain ⟨R⟩ := P.lookup_exists hK T.energy mask
  exact P.assemble T mask R

/-- The profile theorem in the form used for interpolation in dimension. -/
theorem scalar_family {p : ℝ} (hp : 1 ≤ p) (hq : p < 2) : ScalarFamily p := by
  obtain ⟨b,M,hb,hM,h⟩ := scalar_profiles hp hq
  have hbase : 2 ≤ 2 ^ b := by
    simpa using Nat.pow_le_pow_right (show 0 < 2 by decide) hb
  exact ⟨2^b,M,1,hbase,hM,h⟩

end Equilateral.Lower
