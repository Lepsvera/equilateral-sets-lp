import Equilateral.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Instances.Rat
import Mathlib.Tactic.Positivity

/-!
# Rational coordinates at the endpoint

A rational linear functional on the reals can preserve the signs of a
finite list. On these differences it commutes with absolute
value, and hence every sum of such differences.
-/

noncomputable section
open Set
open scoped Classical

namespace Equilateral

/-- A rational linear functional positive on a given finite list of positive reals. -/
theorem positive_projection {ι : Type} [Finite ι] (v : ι → ℝ) :
    ∃ φ : ℝ →ₗ[ℚ] ℚ, ∀ i, 0 < v i → 0 < φ (v i) := by
  let B := Module.Basis.ofVectorSpaceIndex ℚ ℝ
  let b : Module.Basis B ℚ ℝ := Module.Basis.ofVectorSpace ℚ ℝ
  let U : Set (B → ℝ) := ⋂ i, {z | 0 < v i → 0 < b.constr ℚ z (v i)}
  have hu : IsOpen U := by
    apply isOpen_iInter_of_finite
    intro i
    by_cases hi : 0 < v i
    · simp only [hi, true_implies]
      apply isOpen_lt continuous_const
      simp only [Module.Basis.constr_apply, Finsupp.sum, Rat.smul_def]
      exact continuous_finsetSum _ (fun j _ ↦ continuous_const.mul (continuous_apply j))
    · simp [hi]
  have hn : U.Nonempty := by
    refine ⟨b, mem_iInter.mpr (fun i ↦ ?_)⟩
    have hid : b.constr ℚ (fun j ↦ b j) = LinearMap.id := b.constr_self ℚ LinearMap.id
    change 0 < v i → 0 < b.constr ℚ (fun j ↦ b j) (v i)
    rw [hid]
    exact id
  have hd : DenseRange (Pi.map (fun _ : B ↦ fun r : ℚ ↦ (r : ℝ))) :=
    DenseRange.piMap (fun _ ↦ Rat.denseRange_cast)
  obtain ⟨y, hy⟩ := hd.exists_mem_open hu hn
  refine ⟨b.constr ℚ y, fun i hi ↦ ?_⟩
  have hp := (mem_iInter.mp hy i : 0 < v i → 0 < b.constr ℚ
    (Pi.map (fun _ : B ↦ fun r : ℚ ↦ (r : ℝ)) y) (v i)) hi
  have he : ((b.constr ℚ y (v i) : ℚ) : ℝ) =
      b.constr ℚ (Pi.map (fun _ : B ↦ fun r : ℚ ↦ (r : ℝ)) y) (v i) := by
    simp [Module.Basis.constr_apply, Finsupp.sum, Rat.smul_def, Pi.map]
  rw [← he] at hp
  exact_mod_cast hp

/-- An `ℓ₁` configuration can be made unit-equilateral over the rationals
without changing either its dimension or its cardinality. -/
theorem HasConfig.rational {n m : ℕ} (h : HasConfig 1 n m) :
    ∃ x : Fin m → Fin n → ℚ, ∀ i j, i ≠ j → ∑ k, |x i k - x j k| = 1 := by
  obtain ⟨D, hD, x, hx⟩ := h
  let v : Option (Fin m × Fin m × Fin n) → ℝ :=
    fun u ↦ u.elim D fun s ↦ |x s.1 s.2.2 - x s.2.1 s.2.2|
  obtain ⟨φ, hφ⟩ := positive_projection v
  have hD' : 0 < φ D := hφ none hD
  have habs (i j k) : |φ (x i k) - φ (x j k)| = φ |x i k - x j k| := by
    rw [← map_sub]
    have hpos : 0 ≤ φ |x i k - x j k| := by
      rcases (abs_nonneg (x i k - x j k)).eq_or_lt with he | he
      · rw [← he, map_zero]
      exact (hφ (some (i, j, k)) he).le
    rcases le_total 0 (x i k - x j k) with hs | hs
    · rw [abs_of_nonneg hs] at hpos ⊢
      exact abs_of_nonneg hpos
    · rw [abs_of_nonpos hs, map_neg] at hpos ⊢
      exact abs_of_nonpos (neg_nonneg.mp hpos)
  refine ⟨fun i k ↦ φ (x i k) / φ D, fun i j hij ↦ ?_⟩
  have hsum : ∑ k, |x i k - x j k| = D := by
    simpa [powerDist] using hx i j hij
  simp_rw [← sub_div, abs_div, abs_of_pos hD', habs]
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← map_sum, hsum, mul_inv_cancel₀ hD'.ne']

end Equilateral
