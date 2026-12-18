import Equilateral.Metric
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.Fintype.Option
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.Linarith

/-!
# The elementary ranges

For every finite exponent at least one, a translate of a diagonal point
completes the standard basis. In the maximum norm the binary cube is optimal.
-/

noncomputable section
open WithLp
open scoped ENNReal

namespace Equilateral

variable {p : ℝ} {n : ℕ}

private def axis (i : Fin n) (j : Fin n) : ℝ := if j = i then 1 else 0

private lemma axis_dist (hp : p ≠ 0) {i j : Fin n} (hij : i ≠ j) :
    powerDist p (axis i) (axis j) = 2 := by
  calc
    powerDist p (axis i) (axis j) =
        ∑ k, ((if k = i then 1 else 0 : ℝ) + (if k = j then 1 else 0 : ℝ)) := by
      refine Finset.sum_congr rfl (fun k _ ↦ ?_)
      by_cases hi : k = i <;> by_cases hj : k = j
      · exact False.elim (hij (hi.symm.trans hj))
      all_goals simp [axis, hi, hj, hij, Ne.symm hij, Real.zero_rpow hp]
    _ = 2 := by norm_num [Finset.sum_add_distrib]

private lemma axis_diag (i : Fin n) {t : ℝ} (ht : 0 ≤ t) :
    powerDist p (axis i) (fun _ ↦ -t) = (1 + t) ^ p + (n - 1 : ℕ) * t ^ p := by
  unfold powerDist
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [axis, ite_true, sub_neg_eq_add, abs_of_nonneg (add_nonneg zero_le_one ht)]
  congr 1
  calc
    _ = ∑ _ ∈ Finset.univ.erase i, t ^ p := by
      refine Finset.sum_congr rfl (fun j hj ↦ ?_)
      rw [ite_eq_right (Finset.mem_erase.mp hj).1, zero_add, abs_of_nonneg ht]
    _ = _ := by simp [Finset.card_erase_of_mem]

/-- The scalar equation for the last vertex, with a dimension-independent bracket. -/
theorem diagonal_parameter (n : ℕ) (hp : 1 ≤ p) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, (1 + t) ^ p + (n - 1 : ℕ) * t ^ p = 2 := by
  have hp' := zero_lt_one.trans_le hp
  let f (t : ℝ) := (1 + t) ^ p + (n - 1 : ℕ) * t ^ p
  have hf : Continuous f := by
    unfold f
    exact ((continuous_const.add continuous_id).rpow_const fun _ ↦ Or.inr hp'.le).add
      (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hp'.le))
  apply intermediate_value_Icc zero_le_one hf.continuousOn
  constructor
  · norm_num [f, Real.zero_rpow hp'.ne']
  · have h₂ : (2 : ℝ) ^ (1 : ℝ) ≤ 2 ^ p :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hp
    rw [Real.rpow_one] at h₂
    unfold f
    rw [one_add_one_eq_two, Real.one_rpow]
    exact h₂.trans (le_add_of_nonneg_right (by positivity))

/-- The standard basis and one point on the negative diagonal. -/
theorem simplex (n : ℕ) (hp : 1 ≤ p) : HasConfig p n (n+1) := by
  obtain ⟨t, ht, he⟩ := diagonal_parameter n hp
  let X : Option (Fin n) → Fin n → ℝ := fun i ↦ i.elim (fun _ ↦ -t) axis
  have hX : IsPowerEquilateral p 2 X := by
    intro i j hij
    cases i <;> cases j
    · exact False.elim (hij rfl)
    · rw [powerDist_comm]
      exact (axis_diag _ ht.1).trans he
    · exact (axis_diag _ ht.1).trans he
    · exact axis_dist (zero_lt_one.trans_le hp).ne' (fun h ↦ hij (congrArg some h))
  simpa using hX.hasConfig (by norm_num)

theorem simplex_metric (n : ℕ) (hp : 1 ≤ p) :
    UnitConfig (ENNReal.ofReal p) n (n+1) :=
  (simplex n hp).unitConfig hp

/-- All vertices of the binary cube, with their actual maximum-norm distances. -/
theorem cube (n : ℕ) : UnitConfig ∞ n (2 ^ n) := by
  let v (x : Fin n → Bool) : Space ∞ n := toLp ∞ (fun j ↦ if x j then (1 : ℝ) else 0)
  have hv : ∀ x y : Fin n → Bool, x ≠ y → dist (v x) (v y) = 1 := by
    intro x y hxy
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hxy
    let : Nonempty (Fin n) := ⟨j⟩
    rw [PiLp.dist_eq_iSup]
    apply le_antisymm
    · apply ciSup_le
      intro k
      cases h₁ : x k <;> cases h₂ : y k <;> norm_num [v, Real.dist_eq, h₁, h₂]
    · have hj' : dist (v x j) (v y j) = 1 := by
        cases h₁ : x j <;> cases h₂ : y j <;> simp_all only [ne_eq, Bool.false_eq_true,
          not_false_eq_true, not_true_eq_false, Bool.true_eq_false]
        all_goals norm_num [v, Real.dist_eq, h₁, h₂]
      exact hj'.ge.trans (le_ciSup (Finite.bddAbove_range (fun k ↦ dist (v x k) (v y k))) j)
  let e : Fin (2 ^ n) ≃ (Fin n → Bool) := (Fintype.equivFinOfCardEq (by simp)).symm
  have hinj : Function.Injective v := by
    intro x y he
    by_contra h
    have h' := hv x y h
    rw [he, dist_self] at h'
    exact zero_ne_one h'
  exact ⟨⟨v ∘ e, hinj.comp e.injective⟩, fun i j h ↦ hv _ _ (e.injective.ne h)⟩

/-- A coordinate is marked if its value exceeds another value by the diameter.
At a coordinate attaining the distance, exactly the larger endpoint is marked. -/
theorem cube_upper {I : Type} [Fintype I] (x : I → Space ∞ n) {D : ℝ} (hD : 0 < D)
    (hx : ∀ i j, i ≠ j → dist (x i) (x j) = D) :
    Fintype.card I ≤ 2 ^ n := by
  classical
  let code (i : I) (k : Fin n) := decide (∃ j, x i k - x j k = D)
  have hle (i j : I) (k : Fin n) : x i k - x j k ≤ D := by
    by_cases h : i = j
    · simpa [h] using hD.le
    have hd := PiLp.dist_apply_le (x i) (x j) k
    rw [Real.dist_eq, hx i j h] at hd
    exact (le_abs_self _).trans hd
  have sep (i j : I) (k : Fin n) (he : x i k - x j k = D) : code i ≠ code j := by
    intro hij
    have hi : code i k = true := decide_eq_true ⟨j, he⟩
    rw [hij] at hi
    obtain ⟨u, hu⟩ := of_decide_eq_true hi
    linarith [hle i u k]
  have hinj : Function.Injective code := by
    intro i j h
    by_contra hij
    have hd := hx i j hij
    have hne : x i ≠ x j := fun he ↦ by
      rw [he, dist_self] at hd
      exact hD.ne hd
    have hi : Nonempty (Fin n) := by
      by_contra! hno
      exact hne (PiLp.ext fun k ↦ isEmptyElim k)
    obtain ⟨k, hk⟩ := exists_eq_ciSup_of_finite (f := fun k ↦ dist (x i k) (x j k))
    rw [← PiLp.dist_eq_iSup, hd, Real.dist_eq] at hk
    rcases le_total (x j k) (x i k) with h' | h'
    · rw [abs_of_nonneg (sub_nonneg.mpr h')] at hk
      exact sep i j k hk h
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h')] at hk
      exact sep j i k hk h.symm
  simpa using Fintype.card_le_of_injective code hinj

end Equilateral
