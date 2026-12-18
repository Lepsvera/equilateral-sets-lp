import Equilateral.UpperMoment
import Equilateral.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Linear constraints and the quadratic form of an equilateral set

For coefficients of sum zero, the sum of the coordinate pairings is
exactly the Euclidean squared norm of the coefficient vector. This gives
the sharp linear bound on the negative-sign intervals and will identify
the kernel of the approximation map on the other intervals.
-/
noncomputable section
open Finset
namespace Equilateral.Upper

variable {I J : Type} [Fintype I] [Fintype J]

/-- Linear combination of one atom-valued column. -/
def combine (f : I → Atom) : (I → ℝ) →ₗ[ℝ] Atom where
  toFun v := ∑ i, v i • f i
  map_add' x y := by simp [add_smul,sum_add_distrib]
  map_smul' a x := by simp [smul_sum,mul_smul]

theorem combine_apply (f : I → Atom) (v : I → ℝ) :
    combine f v = ∑ i, v i • f i := rfl

theorem combine_single [DecidableEq I] (f : I → Atom) (i : I) :
    combine f (Pi.single i 1) = f i := by
  simp [combine_apply, Pi.single_apply, ite_smul]

theorem combine_vanish {m : ℕ} {f : I → Atom} (hf : ∀ i, Vanishes m (f i)) (v : I → ℝ) :
    Vanishes m (combine f v) := by
  intro r hr
  rw [combine_apply,map_sum]
  exact sum_eq_zero fun i _ ↦ (hf i).smul (v i) r hr

/-- Coefficient mass and weighted moment data in a single map. -/
def constraints (w : I → J → ℝ) : (I → ℝ) →ₗ[ℝ] (ℝ × (J → ℝ)) where
  toFun v := (∑ i, v i, fun j ↦ ∑ i, v i * w i j)
  map_add' x y := by ext <;> simp [add_mul,sum_add_distrib]
  map_smul' a x := by ext <;> simp [mul_assoc,mul_sum]

omit [Fintype J] in
theorem constraints_zero {w : I → J → ℝ} {v : I → ℝ} (h : constraints w v = 0) :
    (∑ i, v i) = 0 ∧ ∀ j, ∑ i, v i * w i j = 0 :=
  ⟨congrArg Prod.fst h, fun j ↦ congrArg (fun t ↦ t.2 j) h⟩

theorem dim_constraints (J : Type) [Fintype J] :
    Module.finrank ℝ (ℝ × (J → ℝ)) = 1 + Fintype.card J := by
  rw [Module.finrank_prod, Module.finrank_self, Module.finrank_fintype_fun_eq_card]

/-- Sum the one-dimensional forms over all coordinates. -/
def totalForm (p : ℝ) (f : I → J → Atom) :
    (I → ℝ) →ₗ[ℝ] (I → ℝ) →ₗ[ℝ] ℝ :=
  ∑ j, (Q p).compl₁₂ (combine fun i ↦ f i j) (combine fun i ↦ f i j)

theorem totalForm_apply (p : ℝ) (f : I → J → Atom) (v u : I → ℝ) :
    totalForm p f v u =
      ∑ j, Q p (combine (fun i ↦ f i j) v) (combine (fun i ↦ f i j) u) := by
  simp [totalForm, LinearMap.sum_apply]

theorem totalForm_single [DecidableEq I] (p : ℝ) (f : I → J → Atom) (i : I) :
    totalForm p f (Pi.single i 1) (Pi.single i 1) = ∑ j, Q p (f i j) (f i j) := by
  simp only [totalForm_apply, combine_single]

private theorem power_form (p : ℝ) (x : I → J → ℝ) (v : I → ℝ) :
    totalForm p (fun i j ↦ dirac (x i j)) v v =
      ∑ i, ∑ k, v i * (v k * (-powerDist p (x i) (x k))) := by
  simp only [totalForm_apply, combine_apply, map_sum, map_smul,
    LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, Q_dirac_dirac, powerDist, ← sum_neg_distrib, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_comm]
  simp only [abs_sub_comm]

/-- An equilateral configuration is a quadratic identity on zero-sum coefficients. -/
theorem simplex_form {p : ℝ} (hp : 0 < p) {x : I → J → ℝ} (hx : IsPowerEquilateral p 1 x)
    {v : I → ℝ} (hv : ∑ i, v i = 0) :
    totalForm p (fun i j ↦ dirac (x i j)) v v = ∑ i, v i^2 := by
  classical
  rw [power_form]
  refine sum_congr rfl fun i _ ↦ ?_
  have hd (k : I) : -powerDist p (x i) (x k) = (if k = i then (1:ℝ) else 0) - 1 := by
    by_cases h : i = k
    · subst k; simp [powerDist_self hp.ne']
    · simp [hx i k h, Ne.symm h]
  simp only [hd, mul_sub, mul_one, mul_ite, mul_zero, sum_sub_distrib, sum_ite_eq',
    mem_univ, ite_true, ← mul_sum, hv]
  ring

theorem norm_zero {v : I → ℝ} (h : ∑ i, v i^2 ≤ 0) : v = 0 := by
  funext i
  have hi := (single_le_sum (s := univ) (f := fun j ↦ v j^2)
    (fun j _ ↦ sq_nonneg _) (mem_univ i)).trans h
  exact sq_eq_zero_iff.mp (le_antisymm hi (sq_nonneg _))

end Equilateral.Upper
