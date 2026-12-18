import Equilateral.Metric
import Mathlib.Data.Set.Card
import Mathlib.Order.SuccPred.ENat

/-!
# Equilateral subsets of the real ℓp spaces

Every finite labelled configuration gives an actual equilateral subset.
Conversely, a uniform bound for finite unit-distance configurations
bounds every equilateral set, including sets of unknown cardinality.
The normalization by a scalar works also for the supremum norm.
-/

noncomputable section
open scoped ENNReal
open WithLp

namespace Equilateral

/-- Read the unit-distance condition as a sum of coordinate powers. -/
theorem UnitConfig.hasConfig {p : ℝ} {n m : ℕ} (h : UnitConfig (ENNReal.ofReal p) n m)
    (hp : 1 ≤ p) : HasConfig p n m := by
  obtain ⟨x,hx⟩ := h
  have hp' : 0 < p := zero_lt_one.trans_le hp
  refine ⟨1,zero_lt_one,fun i ↦ ofLp (x i),?_⟩
  intro i j hij
  have hnonneg : 0 ≤ powerDist p (ofLp (x i)) (ofLp (x j)) :=
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have he := piLp_dist hp' (ofLp (x i)) (ofLp (x j))
  rw [toLp_ofLp,toLp_ofLp,hx i j hij,one_div] at he
  rw [← Real.rpow_inv_rpow hnonneg hp'.ne',← he,Real.one_rpow]

/-- A putative set exceeding the bound would contain N+1 points.
Rescaling them by the reciprocal common distance gives a contradiction. -/
theorem set_upper {q : ℝ≥0∞} {n N : ℕ} (hq : 1 ≤ q)
    (hN : ∀ m, UnitConfig q n m → m ≤ N) (s : Set (Space q n)) {D : ℝ}
    (hD : 0 < D) (hs : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → dist x y = D) :
    s.Finite ∧ s.ncard ≤ N := by
  let : Fact (1 ≤ q) := ⟨hq⟩
  rw [← Set.encard_le_coe_iff_finite_ncard_le]
  by_contra! h
  have hn : ((N+1 : ℕ) : ℕ∞) ≤ s.encard := by
    rw [Nat.cast_succ,ENat.natCast_add_one_le_iff]
    exact h
  obtain ⟨x,hx,hinj⟩ := (Set.le_encard_iff_exists_fin_injective s (N+1)).mp hn
  let y (i : Fin (N+1)) := D⁻¹ • x i
  have hu (i j : Fin (N+1)) (hne : i ≠ j) : dist (y i) (y j) = 1 := by
    unfold y
    rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hD),
      hs _ (hx i) _ (hx j) (hinj.ne hne),inv_mul_cancel₀ hD.ne']
  have hy : Function.Injective y := by
    intro i j he
    by_contra hne
    have ht := hu i j hne
    rw [he,dist_self] at ht
    exact zero_ne_one ht
  exact Nat.not_succ_le_self N (hN _ ⟨⟨y,hy⟩,hu⟩)

/-- Forget the labels while keeping the exact number of points. -/
theorem UnitConfig.toSet {q : ℝ≥0∞} {n m : ℕ} (h : UnitConfig q n m) :
    ∃ s : Set (Space q n), s.Finite ∧ s.ncard = m ∧
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y → dist x y = 1 := by
  obtain ⟨s,hcard,hs⟩ := h.finset
  exact ⟨s,s.finite_toSet,(Set.ncard_coe_finset s).trans hcard,hs⟩

end Equilateral
