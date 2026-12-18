import Equilateral.Atoms
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Walsh analysis on binary spaces

We index by the *frequency* space `F`. A translation is a linear functional
on `F`, so pulling a translation back along a frequency map is just composition.
Both orthogonality relations are proved by a translation that changes the sign
of the summand.
-/

noncomputable section
open scoped Classical

namespace Equilateral

/-- Physical labels of the frequency space `F`. -/
abbrev Label (F : Type) [AddCommGroup F] [Module (ZMod 2) F] := Module.Dual (ZMod 2) F

variable {F : Type} [AddCommGroup F] [Module (ZMod 2) F]

/-- Use a basis to count labels, without choosing a basis in the transform. -/
scoped instance (priority := low) labelFintype [Fintype F] : Fintype (Label F) :=
  Fintype.ofEquiv F (Module.Basis.ofVectorSpace (ZMod 2) F).toDualEquiv.toEquiv

@[simp] theorem card_label (F : Type) [AddCommGroup F] [Module (ZMod 2) F] [Fintype F] :
    Fintype.card (Label F) = Fintype.card F :=
  Fintype.card_congr (Module.Basis.ofVectorSpace (ZMod 2) F).toDualEquiv.symm.toEquiv

/-- The two real values of a binary character. -/
def walshSign (a : ZMod 2) : ℝ := if a = 0 then 1 else -1

@[simp] theorem walshSign_zero : walshSign 0 = 1 := ite_eq_left rfl
@[simp] theorem walshSign_one : walshSign 1 = -1 := ite_eq_right one_ne_zero

theorem walshSign_add (a b : ZMod 2) :
    walshSign (a + b) = walshSign a * walshSign b := by
  have bits : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases bits a with rfl | rfl <;> rcases bits b with rfl | rfl <;>
    simp [show (1 : ZMod 2) + 1 = 0 by decide]

@[simp] theorem walshSign_neg (a : ZMod 2) : walshSign (-a) = walshSign a := by
  simp [walshSign]

/-- The character indexed by a frequency `f`. -/
def chi (f : F) (u : Label F) : ℝ := walshSign (u f)

theorem chi_sign (f : F) (u : Label F) : chi f u = 1 ∨ chi f u = -1 := by
  unfold chi walshSign
  split <;> simp

@[simp] theorem chi_zero (f : F) : chi f 0 = 1 := by simp [chi]
@[simp] theorem zero_chi (u : Label F) : chi 0 u = 1 := by simp [chi]

theorem chi_add (f : F) (u v : Label F) : chi f (u + v) = chi f u * chi f v := by
  simp [chi, walshSign_add]

theorem chi_add_left (f g : F) (u : Label F) : chi (f + g) u = chi f u * chi g u := by
  simp [chi, walshSign_add]

@[simp] theorem chi_neg (f : F) (u : Label F) : chi f (-u) = chi f u := by simp [chi]
@[simp] theorem neg_chi (f : F) (u : Label F) : chi (-f) u = chi f u := by simp [chi]

theorem chi_sub (f : F) (u v : Label F) : chi f (u - v) = chi f u * chi f v := by
  rw [sub_eq_add_neg, chi_add, chi_neg]

theorem chi_sub_left (f g : F) (u : Label F) : chi (f - g) u = chi f u * chi g u := by
  rw [sub_eq_add_neg, chi_add_left, neg_chi]

@[simp] theorem chi_mul_self (f : F) (u : Label F) : chi f u * chi f u = 1 := by
  rw [← chi_sub, sub_self, chi_zero]

@[simp] theorem chi_comp {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
    (f : F) (J : F →ₗ[ZMod 2] V) (z : Label V) :
    chi f (z.comp J) = chi (J f) z := rfl

variable [Fintype F]

private theorem sum_is_zero_by_negation {A : Type} [AddCommGroup A] [Fintype A]
    (h : A → ℝ) (t : A) (ht : ∀ a, h (a + t) = -h a) : ∑ a, h a = 0 := by
  have hsum : ∑ a, h (a + t) = ∑ a, h a := Equiv.sum_comp (Equiv.addRight t) h
  simp only [ht, Finset.sum_neg_distrib] at hsum
  linarith

theorem sum_chi_of_ne_zero {u : Label F} (hu : u ≠ 0) : ∑ f, chi f u = 0 := by
  have h : ∃ t, u t ≠ 0 := by
    by_contra! hz
    exact hu (LinearMap.ext hz)
  obtain ⟨t, ht⟩ := h
  apply sum_is_zero_by_negation (fun f => chi f u) t
  intro f
  rw [chi_add_left, show chi t u = -1 from ite_eq_right ht, mul_neg_one]

theorem sum_chi_label_of_ne_zero {f : F} (hf : f ≠ 0) : ∑ u : Label F, chi f u = 0 := by
  obtain ⟨t, ht⟩ := Module.Projective.exists_dual_ne_zero (ZMod 2) hf
  apply sum_is_zero_by_negation (fun u => chi f u) t
  intro u
  rw [chi_add, show chi f t = -1 from ite_eq_right ht, mul_neg_one]

theorem chi_orthogonal (u v : Label F) :
    ∑ f, chi f u * chi f v = if u = v then (Fintype.card F : ℝ) else 0 := by
  by_cases h : u = v
  · subst v
    simp
  · simp only [ite_eq_right h, ← chi_sub]
    exact sum_chi_of_ne_zero (sub_ne_zero.mpr h)

theorem chi_orthogonal_label (f g : F) :
    ∑ u : Label F, chi f u * chi g u = if f = g then (Fintype.card F : ℝ) else 0 := by
  by_cases h : f = g
  · subst g
    simp
  · simp only [ite_eq_right h, ← chi_sub_left]
    exact sum_chi_label_of_ne_zero (sub_ne_zero.mpr h)

/-- Normalized Walsh transform of the anchored scalar table. -/
def row (P : Label F → ℝ) (f : F) : Atom :=
  (Fintype.card F : ℝ)⁻¹ • ∑ u : Label F, chi f u • D (P u)

theorem walsh_inversion (P : Label F → ℝ) (u : Label F) :
    ∑ f, chi f u • row P f = D (P u) := by
  have hn : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  calc
    _ = (Fintype.card F : ℝ)⁻¹ •
        ∑ f, ∑ v : Label F, (chi f u * chi f v) • D (P v) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [row, smul_comm, Finset.smul_sum]
      simp_rw [smul_smul]
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_smul, chi_orthogonal]
      simp [ite_smul, hn]

end Equilateral
