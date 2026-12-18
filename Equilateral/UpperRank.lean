import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith

/-!
# A trace bound for the dimension of a kernel

Suppose a nonnegative real quadratic form agrees with the Euclidean
squared norm on the kernel of a linear map. Each orthonormal direction
in the kernel then contributes one unit to the trace. We prove the trace
inequality directly by subtracting the projections from the coordinate
vectors, so the bilinear form does not need to be symmetric.
-/

noncomputable section
open Finset Module
namespace Equilateral.Upper

variable {I J V : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- Evaluation of the coordinate decomposition of a vector. -/
private theorem coordinate_sum (u : I → ℝ) :
    ∑ i, u i • (Pi.single i (1 : ℝ) : I → ℝ) = u := by
  ext k
  rw [Finset.sum_apply, sum_eq_single k]
  · simp
  · intro i _ hik
    simp [Pi.single_eq_of_ne hik.symm]
  · simp

omit [DecidableEq I] in
/-- Orthogonal projection onto the span of the given vectors fixes each of them. -/
private theorem projection_sum (u : J → I → ℝ)
    (ho : ∀ j k, ∑ i, u j i * u k i = if j = k then 1 else 0) (j : J) :
    (∑ i, u j i • ∑ k, u k i • u k) = u j := by
  simp_rw [Finset.smul_sum, smul_smul]
  rw [sum_comm]
  simp_rw [← Finset.sum_smul, ho]
  simp [ite_smul]

/-- Each orthonormal direction on which the form is the identity contributes
one unit to the sum over coordinate vectors. -/
private theorem trace_bound (B : (I → ℝ) →ₗ[ℝ] (I → ℝ) →ₗ[ℝ] ℝ)
    (hB : ∀ x, 0 ≤ B x x) (u : J → I → ℝ)
    (ho : ∀ j k, ∑ i, u j i * u k i = if j = k then 1 else 0)
    (hu : ∀ j, B (u j) (u j) = 1) :
    (Fintype.card J : ℝ) ≤ ∑ i : I, B (Pi.single i 1) (Pi.single i 1) := by
  let e : I → I → ℝ := fun i => Pi.single i 1
  let w : I → I → ℝ := fun i => ∑ j, u j i • u j
  let v : I → I → ℝ := fun i => e i - w i
  have hv (j : J) : (∑ i, u j i • v i) = 0 := by
    simp only [v, e, w, smul_sub, sum_sub_distrib, coordinate_sum, projection_sum u ho, sub_self]
  have h₁ : ∑ i, B (v i) (w i) = 0 := by
    have he (i : I) : B (v i) (w i) = ∑ j, B (u j i • v i) (u j) := by
      simp only [w, map_sum, map_smul, LinearMap.smul_apply, smul_eq_mul]
    simp_rw [he]
    rw [sum_comm]
    refine sum_eq_zero fun j _ => ?_
    rw [← LinearMap.sum_apply, ← map_sum, hv, map_zero, LinearMap.zero_apply]
  have h₂ : ∑ i, B (w i) (e i) = (Fintype.card J : ℝ) := by
    have he (i : I) : B (w i) (e i) = ∑ j, B (u j) (u j i • e i) := by
      simp only [w, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    simp_rw [he]
    rw [sum_comm]
    simp only [← map_sum, e, coordinate_sum, hu, sum_const, card_univ, nsmul_eq_mul, mul_one]
  have he (i : I) : B (v i) (v i) = B (e i) (e i) - B (w i) (e i) - B (v i) (w i) := by
    simp only [v, map_sub, LinearMap.sub_apply]
  have h : 0 ≤ ∑ i, B (v i) (v i) := sum_nonneg fun i _ => hB (v i)
  simp_rw [he] at h
  rw [sum_sub_distrib, sum_sub_distrib, h₁, h₂, sub_zero] at h
  exact sub_nonneg.mp h

variable [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- If each coordinate contributes at most one half to the trace, the
codomain needs at least half as many dimensions as the domain. -/
theorem half_rank (L : (I → ℝ) →ₗ[ℝ] V)
    (B : (I → ℝ) →ₗ[ℝ] (I → ℝ) →ₗ[ℝ] ℝ)
    (hB : ∀ x, 0 ≤ B x x)
    (hdiag : ∀ i : I, B (Pi.single i 1) (Pi.single i 1) ≤ 1/2)
    (hker : ∀ x : I → ℝ, L x = 0 → B x x = ∑ i, x i ^ 2) :
    Fintype.card I ≤ 2 * Module.finrank ℝ V := by
  let e := (EuclideanSpace.equiv I ℝ).toLinearEquiv
  let F := L.comp e.toLinearMap
  let K := LinearMap.ker F
  let U := stdOrthonormalBasis ℝ K
  let u : Fin (finrank ℝ K) → I → ℝ := fun j => e (U j).val
  have ho (j k : Fin (finrank ℝ K)) :
      ∑ i, u j i * u k i = if j = k then 1 else 0 := by
    have h := orthonormal_iff_ite.mp U.orthonormal j k
    change inner ℝ (U j).val (U k).val = _ at h
    rw [PiLp.inner_apply] at h
    simp only [Real.inner_apply] at h
    exact h
  have hu (j : Fin (finrank ℝ K)) : B (u j) (u j) = 1 := by
    have hk : L (u j) = 0 := (U j).property
    rw [hker _ hk]
    simpa [sq] using ho j j
  have h := (trace_bound B hB u ho hu).trans (sum_le_sum (fun i _ => hdiag i))
  rw [Fintype.card_fin, sum_const, card_univ, nsmul_eq_mul] at h
  have hdim : 2 * finrank ℝ (LinearMap.ker F) ≤ Fintype.card I := by
    change 2 * finrank ℝ K ≤ Fintype.card I
    exact_mod_cast (show 2 * (finrank ℝ K : ℝ) ≤ Fintype.card I by linarith)
  have hr := F.finrank_range_add_finrank_ker
  rw [finrank_euclideanSpace] at hr
  have hr' := (LinearMap.range F).finrank_le
  omega

end Equilateral.Upper
