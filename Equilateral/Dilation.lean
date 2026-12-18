import Equilateral.Atoms
import Mathlib.LinearAlgebra.BilinearMap

/-!
# Dilation of signed atomic measures
-/

noncomputable section
namespace Equilateral

/-- Multiply every position of an atom by a common scalar, preserving its mass. -/
def dilate (a : ℝ) : Atom →ₗ[ℝ] Atom :=
  Finsupp.linearCombination ℝ fun x : ℝ ↦ dirac (a * x)

@[simp] theorem dilate_dirac (a x : ℝ) : dilate a (dirac x) = dirac (a * x) := by
  simp [dilate, dirac]

@[simp] theorem dilate_D (a x : ℝ) : dilate a (D x) = D (a * x) := by
  simp [D]

@[simp] theorem dilate_one (μ : Atom) : dilate 1 μ = μ := by
  have e : dilate 1 = LinearMap.id := by
    ext x
    simp [dilate, dirac]
  rw [e, LinearMap.id_apply]

theorem dilate_dilate (a b : ℝ) (μ : Atom) :
    dilate a (dilate b μ) = dilate (a*b) μ := by
  have e : (dilate a).comp (dilate b) = dilate (a*b) := by
    ext x
    simp [dilate, dirac, mul_assoc]
  exact DFunLike.congr_fun e μ

/-- Homogeneity is a bilinear identity and needs no moment conditions. -/
theorem Q_dilate (p a : ℝ) (μ ν : Atom) :
    Q p (dilate a μ) (dilate a ν) = |a| ^ p * Q p μ ν := by
  have e : (Q p).compl₁₂ (dilate a) (dilate a) = |a| ^ p • Q p := by
    ext x y
    simp [dilate, dirac, ← mul_sub, abs_mul, Real.mul_rpow (abs_nonneg a) (abs_nonneg _)]
  exact DFunLike.congr_fun (DFunLike.congr_fun e μ) ν

theorem Q_dilate_pos (p : ℝ) {a : ℝ} (ha : 0 < a) (μ ν : Atom) :
    Q p (dilate a μ) (dilate a ν) = a ^ p * Q p μ ν := by
  rw [Q_dilate, abs_of_pos ha]

end Equilateral
