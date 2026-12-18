import Equilateral.UpperMoment
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FunProp

/-!
# A finite interpolation set on the unit interval

For a fixed number of moments, Lagrange interpolation gives a continuous
choice of coefficients. Centering this interpolation at a variable point
`a` makes the residual measure *identically zero* at `a`. Compactness
then gives a finite common set of nodes for any prescribed energy error.
-/
noncomputable section
open scoped Classical
open Finset
namespace Equilateral.Upper

private def knot (m : ℕ) (i : Fin (m+1)) : ℝ := i.val

private def basisValue (m : ℕ) (i : Fin (m+1)) (x : ℝ) :=
  (Lagrange.basis univ (knot m) i).eval x

private theorem basis_cont (m : ℕ) (i : Fin (m+1)) :
    Continuous (basisValue m i) :=
  (Lagrange.basis univ (knot m) i).continuous

open Polynomial in
private theorem reproduce {m r : ℕ} (hr : r ≤ m) (x : ℝ) :
    (∑ i, basisValue m i x * (knot m i)^r) = x^r := by
  have h : Function.Injective (knot m) := by
    intro i j he
    unfold knot at he
    exact Fin.ext (Nat.cast_injective he)
  have hd : ((X : ℝ[X])^r).degree < ↑(univ : Finset (Fin (m+1))).card := by
    rw [degree_X_pow, card_univ, Fintype.card_fin]
    exact_mod_cast Nat.lt_succ_of_le hr
  have he := congrArg (eval x) (Lagrange.eq_interpolate h.injOn hd)
  simp only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X] at he
  exact (sum_congr rfl (fun i _ ↦ mul_comm (basisValue m i x) _)).trans he.symm

private def interpolant (m : ℕ) (a x : ℝ) : Atom :=
  dirac a + ∑ i, (basisValue m i x - basisValue m i a) • dirac (knot m i)

private def errorMeasure (m : ℕ) (a x : ℝ) := dirac x - interpolant m a x

private theorem error_vanishes (m : ℕ) (a x : ℝ) : Vanishes m (errorMeasure m a x) := by
  intro r hr
  simp only [errorMeasure, interpolant, map_sub, map_add, map_sum, map_smul,
    moment_dirac, smul_eq_mul, sub_mul, sum_sub_distrib, reproduce hr]
  ring

private theorem error_cont {p : ℝ} (hp : 0 < p) (m : ℕ) (a : ℝ) :
    Continuous (fun x ↦ Q p (errorMeasure m a x) (errorMeasure m a x)) := by
  simp only [errorMeasure, interpolant, map_sub, map_add, LinearMap.add_apply,
    LinearMap.sub_apply, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul, Q_dirac_dirac]
  have hb := basis_cont m
  fun_prop (disch := exact Or.inr hp.le)

/-- A finite list of nodes sufficient to approximate every scalar in [-1,1].
The coefficients may have either sign, but reproduce moments exactly. -/
theorem unit_mesh {p ε : ℝ} (hp : 0 < p) (m : ℕ) (he : 0 < ε) :
    ∃ (I : Type) (_ : Fintype I) (y : I → ℝ),
      ∀ x : ℝ, |x| ≤ 1 → ∃ w : I → ℝ,
        let r := dirac x - ∑ i, w i • dirac (y i)
        Vanishes m r ∧ Q p r r ≤ ε := by
  let U (a : ℝ) := {x : ℝ | Q p (errorMeasure m a x) (errorMeasure m a x) < ε}
  have ho (a : ℝ) : IsOpen (U a) := isOpen_lt (error_cont hp m a) continuous_const
  have hc : Set.Icc (-1:ℝ) 1 ⊆ ⋃ a, U a := by
    intro x _
    exact Set.mem_iUnion.mpr ⟨x,by simp [U, errorMeasure, interpolant, he]⟩
  obtain ⟨s,hs⟩ := isCompact_Icc.elim_finite_subcover U ho hc
  refine ⟨(↥s ⊕ Fin (m+1)), inferInstance, Sum.elim Subtype.val (knot m), ?_⟩
  intro x hx
  obtain ⟨a,ha,he'⟩ := Set.mem_iUnion₂.mp (hs (abs_le.mp hx))
  let b : ↥s := ⟨a,ha⟩
  let w : (↥s ⊕ Fin (m+1)) → ℝ := Sum.elim (fun i ↦ if i = b then 1 else 0)
    (fun i ↦ basisValue m i x - basisValue m i a)
  refine ⟨w, ?_⟩
  have h : (∑ i, w i • dirac (Sum.elim Subtype.val (knot m) i)) = interpolant m a x := by
    rw [Fintype.sum_sum_type]
    simp [w, ite_smul, b, interpolant]
  dsimp only
  rw [h]
  exact ⟨error_vanishes _ _ _, le_of_lt he'⟩

end Equilateral.Upper
