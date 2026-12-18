import Equilateral.LowerLines
import Equilateral.LowerAlphabet

/-!
# Allocating pairs of scalar values to private lines

A nonzero physical point of the first plane belongs to at most one of the
selected punctured lines. The second plane places the first value at the
origin and the second value on a fixed punctured line. Factoring the two
finite sums gives the exact transform at every dual point.
-/

noncomputable section
open scoped Classical
open Finset

namespace Equilateral.Lower.Plane

variable {F G N : Type} [Field F] [Field G] (s : N ↪ F)

def onLine (t : F × F) (n : N) : Prop := t.1 ≠ 0 ∧ t.2 = s n * t.1

theorem onLine_unique {t : F × F} {n n' : N} (h : onLine s t n) (h' : onLine s t n') :
    n = n' := s.injective (mul_right_cancel₀ h.1 (h.2.symm.trans h'.2))

def place (p : N → ℝ) (t : F × F) : ℝ :=
  if h : ∃ n, onLine s t n then p h.choose else 0

@[simp] theorem place_zero (p : N → ℝ) (y : F) : place s p (0,y) = 0 := by
  simp [place, onLine]

def second (x y : ℝ) (t : G × G) : ℝ :=
  if t.2 = 0 then if t.1 = 0 then x else y else 0

def assign (x y : N → ℝ) (t : (F × F) × (G × G)) : ℝ :=
  place s (fun n ↦ second (x n) (y n) t.2) t.1

theorem assign_zero (x y : N → ℝ) : assign (G := G) s x y 0 = 0 := by
  exact place_zero _ _ _

theorem assign_fixed (t : (F × F) × (G × G)) :
    (∀ x y, assign s x y t = 0) ∨
    (∃ n, ∀ x y, assign s x y t = x n) ∨ (∃ n, ∀ x y, assign s x y t = y n) := by
  by_cases h : ∃ n, onLine s t.1 n
  · by_cases hy : t.2.2 = 0
    · by_cases hx : t.2.1 = 0
      · exact Or.inr (Or.inl ⟨h.choose, fun _ _ ↦ by simp [assign, place, h, second, hy, hx]⟩)
      · exact Or.inr (Or.inr ⟨h.choose, fun _ _ ↦ by simp [assign, place, h, second, hy, hx]⟩)
    · exact Or.inl (fun _ _ ↦ by simp [assign, place, h, second, hy])
  · exact Or.inl (fun _ _ ↦ by simp [assign, place, h])

variable [Fintype N]

theorem D_place (p : N → ℝ) (t : F × F) :
    D (place s p t) = ∑ n, if onLine s t n then D (p n) else 0 := by
  by_cases h : ∃ n, onLine s t n
  · rw [place, dite_eq_left h, sum_eq_single h.choose, ite_eq_left h.choose_spec]
    · intro n _ hn
      exact ite_eq_right fun hm ↦ hn (onLine_unique s hm h.choose_spec)
    · simp
  · push Not at h
    simp [place, h]

variable [Algebra Bit F] [Algebra Bit G] [Fintype F] [Fintype G]

theorem place_transform (β : F × F) (p : N → ℝ) :
    ∑ t, weight β t • D (place s p t) = ∑ n, coeff β (s n) • D (p n) := by
  rw [Fintype.sum_prod_type, ← add_sum_erase _ _ (mem_univ (0 : F))]
  simp only [place_zero, D_zero, smul_zero, sum_const_zero, zero_add]
  calc
    _ = ∑ x ∈ univ.erase (0 : F), ∑ n, weight β (x,s n*x) • D (p n) := by
      refine sum_congr rfl fun x hx ↦ ?_
      have hx' := (mem_erase.mp hx).1
      simp_rw [D_place, smul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun n _ ↦ ?_
      simp [onLine, hx', smul_ite]
    _ = _ := by
      rw [sum_comm]
      simp_rw [← sum_smul, line_sum]

omit [Fintype N] in
theorem second_transform (β : G × G) (x y : ℝ) :
    ∑ t, weight β t • D (second x y t) = D x + coeff β 0 • D y := by
  have h (a : G) :
      ∑ b, weight β (a,b) • D (second x y (a,b)) =
        weight β (a,0) • D (if a = 0 then x else y) := by
    rw [sum_eq_single 0]
    · simp [second]
    · intro b _ hb
      simp [second, hb]
    · simp
  rw [Fintype.sum_prod_type]
  simp_rw [h]
  rw [← add_sum_erase _ _ (mem_univ (0 : G)), ← line_sum, sum_smul]
  have h0 : weight β (0,0) = 1 := weight_zero β
  rw [h0, one_smul, ite_eq_left rfl]
  congr 1
  refine sum_congr rfl fun a ha ↦ ?_
  rw [ite_eq_right (mem_erase.mp ha).1, zero_mul]

theorem assign_transform (β : (F × F) × (G × G)) (x y : N → ℝ) :
    ∑ t, (weight β.1 t.1 * weight β.2 t.2) • D (assign s x y t) =
      ∑ n, coeff β.1 (s n) • (D (x n) + coeff β.2 0 • D (y n)) := by
  rw [Fintype.sum_prod_type, sum_comm]
  simp only [assign]
  simp_rw [mul_comm (weight β.1 _) _, mul_smul, ← smul_sum, place_transform]
  simp_rw [smul_sum]
  rw [sum_comm]
  simp_rw [smul_comm (weight β.2 _) (coeff β.1 _), ← smul_sum, second_transform]

end Equilateral.Lower.Plane
