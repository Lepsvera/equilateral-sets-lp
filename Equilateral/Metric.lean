import Equilateral.Basic
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Tactic.Positivity

/-!
# The metric statement

The target here is mathlib's finite `ℓp` space. Both the distinctness of the
points and their common *unit* distance are included in the conclusion.
-/

noncomputable section

open scoped ENNReal
open WithLp

namespace Equilateral

abbrev Space (p : ℝ≥0∞) (n : ℕ) := PiLp p (fun _ : Fin n ↦ ℝ)

/-- An isometric copy of the unit equilateral metric on `m` points. -/
def UnitConfig (p : ℝ≥0∞) (n m : ℕ) : Prop :=
  ∃ x : Fin m ↪ Space p n, ∀ i j, i ≠ j → dist (x i) (x j) = 1

variable {n m : ℕ} {p : ℝ}

theorem HasConfig.unitPower (h : HasConfig p n m) (hp : p ≠ 0) :
    ∃ x : Fin m → Fin n → ℝ, IsPowerEquilateral p 1 x := by
  obtain ⟨D, hD, y, hy⟩ := h
  let c := D⁻¹ ^ p⁻¹
  have hc : 0 < c := Real.rpow_pos_of_pos (inv_pos.mpr hD) _
  refine ⟨fun i j ↦ c * y i j, fun i j hij ↦ ?_⟩
  rw [powerDist_scale, abs_of_pos hc, hy _ _ hij]
  exact (congrArg (· * D) (Real.rpow_inv_rpow (inv_pos.mpr hD).le hp)).trans
    (inv_mul_cancel₀ hD.ne')

theorem piLp_dist {ι : Type} [Fintype ι] (hp : 0 < p) (x y : ι → ℝ) :
    dist (toLp (ENNReal.ofReal p) x) (toLp (ENNReal.ofReal p) y) =
      powerDist p x y ^ (1 / p) := by
  have hpr := ENNReal.toReal_ofReal hp.le
  rw [PiLp.dist_eq_sum (hpr.symm ▸ hp : 0 < (ENNReal.ofReal p).toReal)]
  simp only [Real.dist_eq, powerDist, hpr]

theorem HasConfig.unitConfig (h : HasConfig p n m) (hp : 1 ≤ p) :
    UnitConfig (ENNReal.ofReal p) n m := by
  have hp' : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨x, hx⟩ := h.unitPower hp'.ne'
  let y : Fin m → Space (ENNReal.ofReal p) n := fun i ↦ toLp _ (x i)
  have inj : Function.Injective y := fun _ _ hxy ↦
    hx.injective hp'.ne' zero_lt_one (congrArg ofLp hxy)
  refine ⟨⟨y, inj⟩, fun i j hij ↦ ?_⟩
  change dist (toLp (ENNReal.ofReal p) (x i)) (toLp (ENNReal.ofReal p) (x j)) = 1
  rw [piLp_dist hp', hx i j hij, Real.one_rpow]

theorem UnitConfig.finset {q : ℝ≥0∞} (h : UnitConfig q n m) :
    ∃ s : Finset (Space q n), s.card = m ∧
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y → dist x y = 1 := by
  obtain ⟨x, hx⟩ := h
  refine ⟨Finset.univ.map x, by simp, ?_⟩
  intro y hy z hz hne
  obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hy
  obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hz
  exact hx i j (fun he ↦ hne (congrArg x he))

end Equilateral
