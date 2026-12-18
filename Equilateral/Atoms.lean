import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring

/-!
# Signed atomic measures and the distance kernel

All measures used here have finite support. The free real vector space on `ℝ`
allows both positive and negative masses. In particular, the identities below
make no definiteness assumption on the kernel.
-/

noncomputable section

namespace Equilateral

/-- A finitely supported signed measure on the real line. -/
abbrev Atom := ℝ →₀ ℝ

/-- Unit mass at `x`. -/
def dirac (x : ℝ) : Atom := Finsupp.single x 1

/-- Anchor a scalar at zero, so that a zero in a table contributes nothing. -/
def D (x : ℝ) : Atom := dirac x - dirac 0

/-- Extend `-|x-y|^p` bilinearly to signed measures. -/
def Q (p : ℝ) : Atom →ₗ[ℝ] Atom →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ fun x : ℝ =>
    Finsupp.linearCombination ℝ fun y : ℝ => -|x - y| ^ p

@[simp] theorem D_zero : D 0 = 0 := sub_self _

@[simp] theorem Q_single_single (p x y a b : ℝ) :
    Q p (Finsupp.single x a) (Finsupp.single y b) = a * (b * (-|x - y| ^ p)) := by
  simp [Q]

@[simp] theorem Q_dirac_dirac (p x y : ℝ) :
    Q p (dirac x) (dirac y) = -|x - y| ^ p := by
  simp [dirac]

theorem Q_comm (p : ℝ) (μ ν : Atom) : Q p μ ν = Q p ν μ := by
  have h : Q p = (Q p).flip := by
    ext x y
    simp [abs_sub_comm]
  exact congrArg (fun B : Atom →ₗ[ℝ] Atom →ₗ[ℝ] ℝ => B μ ν) h

theorem Q_D_D {p : ℝ} (hp : 0 < p) (x y : ℝ) :
    Q p (D x) (D y) = |x| ^ p + |y| ^ p - |x - y| ^ p := by
  simp only [D, map_sub, LinearMap.sub_apply, Q_dirac_dirac, sub_zero, zero_sub, abs_neg,
    abs_zero, Real.zero_rpow hp.ne']
  ring

theorem Q_D_self {p : ℝ} (hp : 0 < p) (x : ℝ) :
    Q p (D x) (D x) = 2 * |x| ^ p := by
  rw [Q_D_D hp, sub_self, abs_zero, Real.zero_rpow hp.ne', sub_zero, two_mul]

theorem Q_polarization {p : ℝ} (hp : 0 < p) (x y : ℝ) :
    Q p (D x) (D x) + Q p (D y) (D y) - 2 * Q p (D x) (D y) =
      2 * |x - y| ^ p := by
  rw [Q_D_self hp, Q_D_self hp, Q_D_D hp]
  ring

theorem Q_sum_left {ι : Type*} (p : ℝ) (s : Finset ι) (μ : ι → Atom) (ν : Atom) :
    Q p (∑ i ∈ s, μ i) ν = ∑ i ∈ s, Q p (μ i) ν := by
  rw [map_sum, LinearMap.sum_apply]

theorem Q_smul_left (p a : ℝ) (μ ν : Atom) :
    Q p (a • μ) ν = a * Q p μ ν := by
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul]

end Equilateral
