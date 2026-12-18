import Equilateral.WalshBasic
import Mathlib.LinearAlgebra.Pi

/-!
# Binary stages and residue characters

Digits are arbitrary binary words, interpreted as integers by a fixed
bijection. A pair of distinct low-digit residues differs in some bit.
Reading that bit gives a linear character constant on either residue class.
-/

noncomputable section
open scoped Classical

namespace Equilateral.Lower

abbrev Stage (J b : ℕ) := Fin J → Fin b → ZMod 2

namespace Stage

variable {J b : ℕ}

def word (b : ℕ) : (Fin b → ZMod 2) ≃ Fin (2^b) :=
  Fintype.equivOfCardEq (by simp [ZMod.card])

def digits : Stage J b ≃ (Fin J → Fin (2^b)) :=
  Equiv.piCongrRight fun _ ↦ word b

@[simp] theorem digits_apply (i : Stage J b) (j : Fin J) :
    digits i j = word b (i j) := rfl

@[simp] theorem card (J b : ℕ) : Fintype.card (Stage J b) = (2^b)^J := by
  simp [Stage, ZMod.card]

abbrev Res (b : ℕ) (v : Fin J) := Fin (v.val+1) → Fin (2^b)

@[simp] theorem card_res (v : Fin J) (b : ℕ) :
    Fintype.card (Res b v) = (2^b)^(v.val+1) := by simp [Res]

def lowerIndex (v : Fin J) (j : Fin (v.val+1)) : Fin J :=
  ⟨j.val, lt_of_lt_of_le j.isLt v.isLt⟩

theorem lowerIndex_le (v : Fin J) (j : Fin (v.val+1)) : lowerIndex v j ≤ v :=
  Nat.le_of_lt_succ j.isLt

def res (v : Fin J) (i : Stage J b) : Res b v := fun j ↦ digits i (lowerIndex v j)

theorem res_eq_iff (v : Fin J) (i k : Stage J b) :
    res v i = res v k ↔ ∀ j ≤ v, digits i j = digits k j := by
  constructor
  · intro h j hj
    exact congrFun h ⟨j.val, Nat.lt_succ_of_le hj⟩
  · intro h
    funext j
    exact h (lowerIndex v j) (lowerIndex_le v j)

theorem separate {v : Fin J} {r s : Res b v} (h : r ≠ s) :
    ∃ ℓ : Label (Stage J b), ∀ i k, res v i = r → res v k = s → ℓ i ≠ ℓ k := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp h
  have hword : (word b).symm (r j) ≠ (word b).symm (s j) :=
    (word b).symm.injective.ne hj
  obtain ⟨d, hd⟩ := Function.ne_iff.mp hword
  let ℓ : Label (Stage J b) :=
    { toFun := fun i ↦ i (lowerIndex v j) d
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine ⟨ℓ, ?_⟩
  intro i k hi hk
  have hi' : word b (i (lowerIndex v j)) = r j := congrFun hi j
  have hk' : word b (k (lowerIndex v j)) = s j := congrFun hk j
  rw [← hi', ← hk', Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hd
  exact hd

theorem separate_sign {v : Fin J} {r s : Res b v} (h : r ≠ s) :
    ∃ ℓ : Label (Stage J b), ∀ i k, res v i = r → res v k = s → chi i ℓ * chi k ℓ = -1 := by
  obtain ⟨ℓ, hℓ⟩ := separate h
  refine ⟨ℓ, ?_⟩
  intro i k hi hk
  rw [← chi_sub_left, chi]
  exact ite_eq_right (by rw [map_sub]; exact sub_ne_zero.mpr (hℓ i k hi hk))

end Stage

end Equilateral.Lower
