import Equilateral.Field
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Two

/-!
# The binary field sum for one test pair

An active bilinear term has flat Walsh magnitude. Switching it off
forces both linear terms to vanish. The latter rule will recover a
micro word and a stage from a failed test.
-/

noncomputable section
open scoped Classical
open Finset
namespace Equilateral.Higher.Isolation
local notation "𝔽" => ZMod 2

variable {F : Type} [Field F] [Algebra 𝔽 F]

def tr (x : F) : 𝔽 := Algebra.trace 𝔽 F x

def tw (x : F) : ℝ := walshSign (tr x)

@[simp] theorem tr_zero : tr (0 : F) = 0 := map_zero _

theorem tr_add (x y : F) : tr (x+y) = tr x + tr y := map_add _ _ _

@[simp] theorem tw_zero : tw (0 : F) = 1 := by simp [tw]

theorem tw_add (x y : F) : tw (x+y) = tw x * tw y := by rw [tw, tr_add, walshSign_add]; rfl

@[simp] theorem tw_abs (x : F) : |tw x| = 1 := by unfold tw walshSign; split <;> simp

@[simp] theorem tw_sq (x : F) : tw x ^ 2 = 1 := by unfold tw walshSign; split <;> norm_num

variable [Fintype F]

def pairLabel (F : Type) [Field F] [Algebra 𝔽 F] [Fintype F] :
    (F × F) ≃ₗ[𝔽] Label (F × F) :=
  let e := fieldLabel _ (trace_ne_zero F)
  (e.prodCongr e).trans (prodLabel F F)

theorem pairLabel_apply (u x : F × F) :
    pairLabel F u x = tr (x.1*u.1 + x.2*u.2) := by
  rw [tr_add, mul_comm x.1, mul_comm x.2]
  rfl

/-- Unnormalized two-variable character sum. -/
def gate (s a b : F) : ℝ :=
  if s = 0 then
    if a = 0 ∧ b = 0 then (Fintype.card F : ℝ)^2 else 0
  else (Fintype.card F : ℝ) * tw ((a / s) * b)

theorem gate_sum (s a b : F) :
    (∑ u : F × F, tw (s*(u.1*u.2) + a*u.1 + b*u.2)) = gate s a b := by
  rw [Fintype.sum_prod_type, sum_comm]
  have h (v : F) : (∑ u : F, tw (s*(u*v)+a*u+b*v)) =
      (if s*v + a = 0 then (Fintype.card F : ℝ) else 0) * tw (b*v) := by
    rw [← field_char_sum _ (trace_ne_zero F), sum_mul]
    refine sum_congr rfl fun u _ ↦ ?_
    rw [tw_add, show s*(u*v)+a*u = (s*v+a)*u by ring]
    rfl
  simp_rw [h]
  unfold gate
  by_cases hs : s = 0
  · subst s
    simp only [zero_mul, zero_add, ↓reduceIte, ← mul_sum]
    rw [show (∑ v, tw (b*v)) = _ from field_char_sum _ (trace_ne_zero F) b]
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha,hb,sq]
  · let : CharP F 2 := charP_of_injective_algebraMap' 𝔽 2
    have he (v : F) : s*v + a = 0 ↔ v = a/s := by
      rw [CharTwo.add_eq_zero, mul_comm, eq_div_iff hs]
    simp [he, hs, ite_mul, mul_comm b]

theorem gate_pass {s : F} (hs : s ≠ 0) (a b : F) :
    gate s a b ^ 2 = (Fintype.card F : ℝ)^2 := by
  rw [gate, ite_eq_right hs, mul_pow, tw_sq, mul_one]

theorem gate_product {s : F} (hs : s ≠ 0) (a b b' : F) :
    gate s a b * gate s a b' = (Fintype.card F : ℝ)^2 * tw ((a/s) * (b+b')) := by
  rw [gate, gate, ite_eq_right hs, ite_eq_right hs, mul_mul_mul_comm, ← tw_add,
    ← mul_add, sq]

theorem gate_fail {a b : F} (h : gate 0 a b ≠ 0) : a = 0 ∧ b = 0 := by
  by_contra hn
  simp [gate, hn] at h

theorem gate_zero_abs (a b : F) :
    gate 0 a b = 0 ∨ |gate 0 a b| = (Fintype.card F : ℝ)^2 := by
  by_cases h : a = 0 ∧ b = 0
  · right
    simp [gate, h]
  · left
    simp [gate, h]

theorem gate_sq_congr {s t : F} (h : s = 0 ↔ t = 0) (a b : F) :
    gate s a b ^ 2 = gate t a b ^ 2 := by
  by_cases hs : s = 0
  · rw [hs, h.mp hs]
  rw [gate_pass hs, gate_pass (mt h.mpr hs)]

end Equilateral.Higher.Isolation
