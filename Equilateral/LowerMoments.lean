import Equilateral.Dilation
import Mathlib.Basic.Real.Sign
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Moment cancellation and a movable pair of dipoles

The two terms removed from a distant interaction are the total mass away
from the origin and a signed moment of order `p-1`. A reset reverses these
two quantities exactly. The contacts have zero value for both throughout
their parameter interval.
-/

noncomputable section
open Finset
namespace Equilateral.Lower

def offOrigin : Atom →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ (fun x => if x = 0 then 0 else 1)

def signedMoment (p : ℝ) : Atom →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ (fun x => Real.sign x * |x| ^ (p-1))

/-- The two linear constraints on a row. -/
def Neutral (p : ℝ) (μ : Atom) : Prop := offOrigin μ = 0 ∧ signedMoment p μ = 0

@[simp] theorem offOrigin_D (x : ℝ) : offOrigin (D x) = if x = 0 then 0 else 1 := by
  simp [offOrigin, D, dirac]

@[simp] theorem signedMoment_D (p x : ℝ) :
    signedMoment p (D x) = Real.sign x * |x| ^ (p-1) := by
  simp [signedMoment, D, dirac]

namespace Neutral

variable {p : ℝ} {μ ν : Atom}

theorem zero (p : ℝ) : Neutral p 0 := by simp [Neutral]

theorem add (h : Neutral p μ) (k : Neutral p ν) : Neutral p (μ + ν) := by
  simp [Neutral, h.1, h.2, k.1, k.2]

theorem smul (h : Neutral p μ) (a : ℝ) : Neutral p (a • μ) := by
  simp [Neutral, h.1, h.2]

theorem sum {ι : Type*} {s : Finset ι} {f : ι → Atom} (h : ∀ i ∈ s, Neutral p (f i)) :
    Neutral p (∑ i ∈ s, f i) := by
  unfold Neutral
  rw [map_sum, map_sum]
  exact ⟨sum_eq_zero fun i hi => (h i hi).1, sum_eq_zero fun i hi => (h i hi).2⟩

end Neutral

/-- Subtract the two leading terms in the second variable. -/
def remainder (p r : ℝ) : Atom →ₗ[ℝ] ℝ :=
  Q p (D r) - |r| ^ p • offOrigin - (p * r) • signedMoment p

theorem Neutral.remainder_eq {p : ℝ} {μ : Atom} (h : Neutral p μ) (r : ℝ) :
    remainder p r μ = Q p (D r) μ := by
  simp [remainder, h.1, h.2]

theorem remainder_D (p r : ℝ) {y : ℝ} (hy : y ≠ 0) :
    remainder p r (D y) =
    Q p (D r) (D y) - |r| ^ p - p*r*(Real.sign y * |y|^(p-1)) := by
  simp [remainder, hy]

/-- Two contracted copies, with opposite orientations. -/
def reset (m R : ℝ) : Atom →ₗ[ℝ] Atom := m • dilate (-R) - (m + 1) • dilate R

theorem reset_D (m R x : ℝ) :
    reset m R (D x) = m • (D (-(R*x)) - D (R*x)) + (D 0 - D (R*x)) := by
  simp [reset]
  module

private theorem sign_pos_mul {R : ℝ} (h : 0 < R) (x : ℝ) :
    Real.sign (R*x) = Real.sign x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx, Real.sign_of_neg (mul_neg_of_pos_of_neg h hx)]
  · simp
  · rw [Real.sign_of_pos hx, Real.sign_of_pos (mul_pos h hx)]

theorem reset_offOrigin {R : ℝ} (m : ℝ) (hR : 0 < R) (μ : Atom) :
    offOrigin (reset m R μ) = -offOrigin μ := by
  have he : offOrigin.comp (reset m R) = -offOrigin := by
    ext x
    simp [reset, dilate, offOrigin, dirac, hR.ne']
  exact DFunLike.congr_fun he μ

theorem reset_signedMoment {R m p : ℝ} (hR : 0 < R) (hm : (2*m+1)*R^(p-1) = 1)
    (μ : Atom) : signedMoment p (reset m R μ) = -signedMoment p μ := by
  have he : (signedMoment p).comp (reset m R) = -signedMoment p := by
    ext x
    simp [reset, dilate, signedMoment, dirac, Real.sign_neg, sign_pos_mul hR, abs_mul,
      abs_of_pos hR, Real.mul_rpow hR.le (abs_nonneg x)]
    linear_combination -(Real.sign x * |x|^(p-1)) * hm
  exact DFunLike.congr_fun he μ

theorem reset_neutral {R m p : ℝ} (hR : 0 < R) (hm : (2*m+1)*R^(p-1) = 1)
    (μ : Atom) {ν : Atom} (hν : Neutral p ν) :
    Neutral p (μ + reset m R (μ-ν)) := by
  simp [Neutral, reset_offOrigin m hR, reset_signedMoment hR hm, hν.1, hν.2]

/-- Linear interpolation from `δ` to `1` on the interval `[-1,1]`. -/
def slide (δ x : ℝ) : ℝ := δ + (1-δ) * ((x+1)/2)

@[simp] theorem slide_one (δ : ℝ) : slide δ 1 = 1 := by unfold slide; ring
@[simp] theorem slide_neg_one (δ : ℝ) : slide δ (-1) = δ := by unfold slide; ring

theorem slide_mem {δ x : ℝ} (hδ : δ ≤ 1) (hx : x ∈ Set.Icc (-1:ℝ) 1) :
    slide δ x ∈ Set.Icc δ 1 := by
  unfold slide
  constructor <;> nlinarith [hx.1, hx.2]

/-- The two atoms of a contact move in opposite directions. -/
def contact (δ a x : ℝ) : Atom :=
  (D (a * slide δ x) - D (a * slide δ (-x))) +
  (D (-(a * slide δ x)) - D (-(a * slide δ (-x))))

theorem contact_neg (δ a x : ℝ) : contact δ a (-x) = -contact δ a x := by
  simp only [contact, neg_neg]
  abel

theorem contact_dilate (δ a x : ℝ) :
    contact δ a x = dilate a (contact δ 1 x) := by simp [contact]

theorem contact_neutral (p : ℝ) {δ a x : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (ha : 0 < a)
    (hx : x ∈ Set.Icc (-1:ℝ) 1) : Neutral p (contact δ a x) := by
  have hx' : -x ∈ Set.Icc (-1:ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have h₁ := (mul_pos ha (hδ.trans_le (slide_mem hδ' hx).1)).ne'
  have h₂ := (mul_pos ha (hδ.trans_le (slide_mem hδ' hx').1)).ne'
  simp [Neutral, contact, h₁, h₂, Real.sign_neg]

end Equilateral.Lower
