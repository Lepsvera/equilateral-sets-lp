import Equilateral.HigherGate
import Equilateral.HigherIsolation
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-!
# Digit cells

At marker i the first i digits are zero and the remaining digits are
free. Each digit consists of n independent field pairs. The squared
Walsh magnitude of a free digit is its cardinality whenever the native
core word is nonzero. At the zero word its magnitude is zero or the
whole cardinality.
-/

noncomputable section
open scoped Classical
open Finset
namespace Equilateral.Higher.Isolation
local notation "𝔽" => ZMod 2

variable {Y : Type} [Field Y] [Algebra 𝔽 Y] [Fintype Y]

abbrev Grid (ι Y : Type) := ι → Y × Y

def gridLabel (ι Y : Type) [Fintype ι] [Field Y] [Algebra 𝔽 Y] [Fintype Y] :
    Grid ι Y ≃ₗ[𝔽] Label (Grid ι Y) :=
  (LinearEquiv.piCongrRight fun _ : ι ↦ pairLabel Y).trans (piLabel fun _ => Y × Y)

theorem grid_chi {ι : Type} [Fintype ι] (x u : Grid ι Y) :
    chi x (gridLabel ι Y u) = ∏ k, tw ((x k).1*(u k).1 + (x k).2*(u k).2) := by
  simp only [gridLabel, LinearEquiv.trans_apply, chi, piLabel_apply, walshSign_sum,
    LinearEquiv.piCongrRight_apply, pairLabel_apply, tw]

abbrev Digit (s n : ℕ) := Stage s × Fin n

abbrev Digits (s n : ℕ) (Y : Type) := Grid (Digit s n) Y

variable {s n : ℕ}

def free (n : ℕ) (i : Stage s) : Finset (Digit s n) := Ici i ×ˢ univ

theorem card_free (n : ℕ) (i : Stage s) : (free n i).card = n * (2^s-i.val) := by
  rw [free, card_product, Fin.card_Ici, Finset.card_univ, Fintype.card_fin, Nat.mul_comm]

def active (i : Stage s) (u : Digits s n Y) : Prop := ∀ k, k ∈ free n i ∨ u k = 0

def digits (β : Y) (x : Digits s n Y) (i : Stage s) : ℝ :=
  ∏ k ∈ free n i, gate β (x k).1 (x k).2

def digitPhase (β : Y) (u : Digits s n Y) : 𝔽 := ∑ k, tr (β * ((u k).1 * (u k).2))

theorem digits_sum (β : Y) (x : Digits s n Y) (i : Stage s) :
    (∑ u, if active i u then
      chi x (gridLabel (Digit s n) Y u) * walshSign (digitPhase β u) else 0) =
        digits β x i := by
  let f (k : Digit s n) (v : Y × Y) :=
    if k ∈ free n i ∨ v = 0 then
      tw (β*(v.1*v.2) + (x k).1*v.1 + (x k).2*v.2) else 0
  have h (u : Digits s n Y) :
      (if active i u then chi x (gridLabel (Digit s n) Y u) *
        walshSign (digitPhase β u) else 0) = ∏ k, f k (u k) := by
    rw [grid_chi, digitPhase, walshSign_sum, ← prod_mul_distrib]
    unfold active f
    rw [Fintype.prod_ite_zero]
    congr 1
    refine prod_congr rfl fun k _ ↦ ?_
    rw [add_assoc (β*_)]
    rw [tw_add (β*_), mul_comm]
    rfl
  have h' (k : Digit s n) : (∑ v, f k v) =
      if k ∈ free n i then gate β (x k).1 (x k).2 else 1 := by
    by_cases hk : k ∈ free n i
    · simpa [f, hk] using gate_sum β (x k).1 (x k).2
    · simp [f, hk]
  simp_rw [h]
  rw [← Fintype.prod_sum f]
  simp_rw [h']
  rw [prod_ite_mem, univ_inter]
  rfl

def period (Y : Type) [Fintype Y] (n : ℕ) : ℝ := ((Fintype.card Y : ℝ)^2)^n

theorem digits_sq {β : Y} (hβ : β ≠ 0) (x : Digits s n Y) (i : Stage s) :
    digits β x i ^ 2 = period Y n ^ (2^s-i.val) := by
  rw [digits, ← prod_pow]
  simp_rw [gate_pass hβ]
  rw [prod_const, card_free, pow_mul]
  rfl

theorem digits_scale {β : Y} (hβ : β ≠ 0) (x : Digits s n Y) (i : Stage s) :
    digits β x i ^ 2 * period Y n ^ i.val = period Y n ^ (2^s) := by
  rw [digits_sq hβ, ← pow_add, Nat.sub_add_cancel i.isLt.le]

theorem digits_histogram (x : Digits s n Y) (i : Stage s) :
    digits 0 x i = 0 ∨ |digits 0 x i| = period Y n ^ (2^s-i.val) := by
  by_cases h : digits 0 x i = 0
  · exact Or.inl h
  right
  rw [digits, Finset.abs_prod]
  have he (k : Digit s n) (hk : k ∈ free n i) :
      |gate 0 (x k).1 (x k).2| = (Fintype.card Y : ℝ)^2 :=
    (gate_zero_abs _ _).resolve_left ((prod_ne_zero_iff.mp h) k hk)
  rw [prod_congr rfl he, prod_const, card_free, pow_mul]
  rfl

end Equilateral.Higher.Isolation
