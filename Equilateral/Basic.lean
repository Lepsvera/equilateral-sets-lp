import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum

/-!
# Finite configurations

The working quantity is the sum of coordinate distance powers. The equivalence
with the metric on `PiLp` is proved separately in `Equilateral.Metric`.
-/

noncomputable section

namespace Equilateral

/-- Sum of the `p`th powers of the coordinate differences. -/
def powerDist {ι : Type} [Fintype ι] (p : ℝ) (x y : ι → ℝ) : ℝ :=
  ∑ j, |x j - y j| ^ p

/-- A labelled configuration with constant off-diagonal distance power. -/
def IsPowerEquilateral {ι I : Type} [Fintype ι] (p D : ℝ) (x : I → ι → ℝ) : Prop :=
  ∀ i j, i ≠ j → powerDist p (x i) (x j) = D

/-- Existence of `m` equilateral points in dimension `n`, of positive distance power. -/
def HasConfig (p : ℝ) (n m : ℕ) : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∃ x : Fin m → Fin n → ℝ, IsPowerEquilateral p D x

variable {ι κ I J : Type} [Fintype ι] [Fintype κ] {p D : ℝ}

@[simp]
theorem powerDist_self (hp : p ≠ 0) (x : ι → ℝ) : powerDist p x x = 0 := by
  simp [powerDist, Real.zero_rpow hp]

theorem powerDist_comm (x y : ι → ℝ) : powerDist p x y = powerDist p y x := by
  exact Finset.sum_congr rfl (fun _ _ ↦ by rw [abs_sub_comm])

theorem powerDist_reindex (e : κ ≃ ι) (x y : ι → ℝ) :
    powerDist p (x ∘ e) (y ∘ e) = powerDist p x y :=
  Fintype.sum_equiv e _ _ (fun _ ↦ rfl)

theorem powerDist_sum (x y : ι ⊕ κ → ℝ) :
    powerDist p x y = powerDist p (x ∘ Sum.inl) (y ∘ Sum.inl) +
      powerDist p (x ∘ Sum.inr) (y ∘ Sum.inr) :=
  Fintype.sum_sum_type _

theorem powerDist_scale (c : ℝ) (x y : ι → ℝ) :
    powerDist p (fun i ↦ c * x i) (fun i ↦ c * y i) = |c| ^ p * powerDist p x y := by
  simp only [powerDist, Finset.mul_sum, ← mul_sub, abs_mul,
    Real.mul_rpow (abs_nonneg c) (abs_nonneg _)]

theorem IsPowerEquilateral.injective {x : I → ι → ℝ}
    (hx : IsPowerEquilateral p D x) (hp : p ≠ 0) (hD : 0 < D) : Function.Injective x := by
  intro i j hij
  by_contra h
  have he := hx i j h
  rw [hij, powerDist_self hp] at he
  exact hD.ne he

theorem IsPowerEquilateral.hasConfig [Fintype I] {x : I → ι → ℝ}
    (hx : IsPowerEquilateral p D x) (hD : 0 < D) :
    HasConfig p (Fintype.card ι) (Fintype.card I) := by
  refine ⟨D, hD, fun i ↦ x ((Fintype.equivFin I).symm i) ∘ (Fintype.equivFin ι).symm, ?_⟩
  intro i j hij
  rw [powerDist_reindex]
  exact hx _ _ ((Fintype.equivFin I).symm.injective.ne hij)

theorem HasConfig.weaken {n m m' : ℕ} (h : HasConfig p n m) (hm : m' ≤ m) :
    HasConfig p n m' := by
  obtain ⟨d, hd, x, hx⟩ := h
  exact ⟨d, hd, x ∘ Fin.castLE hm, fun i j hij ↦
    hx _ _ (fun he ↦ hij (Fin.ext (congrArg (fun z : Fin m ↦ z.val) he)))⟩

theorem HasConfig.pad {n m n' : ℕ} (h : HasConfig p n m) (hp : p ≠ 0) (hn : n ≤ n') :
    HasConfig p n' m := by
  obtain ⟨d, hd, x, hx⟩ := h
  let e : Fin n' ≃ Fin n ⊕ Fin (n' - n) :=
    (finCongr (Nat.add_sub_of_le hn).symm).trans finSumFinEquiv.symm
  refine ⟨d, hd, fun i ↦ Sum.elim (x i) (fun _ ↦ (0 : ℝ)) ∘ e, ?_⟩
  intro i j hij
  rw [powerDist_reindex, powerDist_sum]
  change powerDist p (x i) (x j) +
    powerDist p (fun _ : Fin (n' - n) ↦ (0 : ℝ)) (fun _ ↦ 0) = d
  rw [powerDist_self hp, add_zero, hx _ _ hij]

end Equilateral
