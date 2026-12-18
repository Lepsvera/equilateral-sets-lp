import Equilateral.HigherPhase

/-!
# Bit budget and exceptional set

The two active fields have dimensions fixed by the linear equivalences
of the room. For each test the exceptional set fixes one field element.
Translating that element gives disjoint copies indexed by the whole
outer field and yields the required counting inequality.
-/

noncomputable section
open scoped Classical
open Finset
namespace Equilateral.Higher.Isolation
local notation "𝔽" => ZMod 2

theorem bits_fun (I V : Type) [Fintype I] [Fintype V] [AddCommGroup V] [Module 𝔽 V] :
    bits (I → V) = Fintype.card I * bits V := by
  apply bits_from_card
  rw [Fintype.card_fun, card_bits V, ← pow_mul, Nat.mul_comm]

def budget (Y : Type) [Field Y] [Algebra 𝔽 Y] [Fintype Y] (C n : ℕ) : ℕ :=
  n * (2 * bits Y) + (Fintype.card Y + 2) +
    16 * (Fintype.card Y + 1) * (bits Y + C + 2)

private theorem macro_bound (s a b y C n : ℕ) (hb : b ≤ C * (s+1)^2) :
    s + 2^s*n * (a+a) + (y+(s+1)) * ((s+(a+b)+s) + (s+(a+b)+s)) ≤
      (n*(2*a) + (y+2) + 16*(y+1)*(a+C+2)) * 2^s := by
  have h₀ : s ≤ 2^s := Nat.lt_two_pow_self.le
  have h₁ : y+(s+1) ≤ (y+1)*(s+1) := by nlinarith
  have h₂ : s+(a+b)+s ≤ (a+C+2)*(s+1)^2 := by
    have ha : a ≤ a*(s+1)^2 := Nat.le_mul_of_pos_right _ (by positivity)
    have hs : s ≤ (s+1)^2 := by nlinarith
    nlinarith
  have h₃ : (y+(s+1)) * ((s+(a+b)+s) + (s+(a+b)+s)) ≤
      16*(y+1)*(a+C+2) * 2^s := by
    calc
      _ ≤ (y+1)*(s+1) * (2*((a+C+2)*(s+1)^2)) := Nat.mul_le_mul h₁ (by omega)
      _ = 2*(y+1)*(a+C+2)*(s+1)^3 := by ring
      _ ≤ 2*(y+1)*(a+C+2)*(8*2^s) := Nat.mul_le_mul_left _ (cube_le_two_pow _)
      _ = _ := by ring
  have h₄ : s ≤ (y+2)*2^s := h₀.trans (Nat.le_mul_of_pos_left _ (by omega))
  linarith

variable {s n C : ℕ} {Y Z B L : Type} [Field Y] [Algebra 𝔽 Y] [AddCommGroup Z] [Module 𝔽 Z]
  [Field B] [Algebra 𝔽 B] [Field L] [Algebra 𝔽 L]
  [Fintype Y] [Fintype L] [Fintype Z]

namespace Room

variable (A : Room s Y Z B L)

include A in
omit [Fintype L] in
theorem bits_L [Fintype B] : bits L = s + (bits Y + bits Z) + s := by
  have hb : bits B = s + (bits Y + bits Z) := by
    rw [← bits_prod, ← marker_bits s, ← bits_prod]
    exact A.lo.symm.finrank_eq
  calc
    _ = bits (B × MarkerFreq s) := A.hi.symm.finrank_eq
    _ = _ := by rw [bits_prod, markerFreq_bits, hb]

include A in
theorem size [Fintype B] (n : ℕ) (hz : Fintype.card Z ≤ 2^(C*(s+1)^2)) :
    bits (Macro s n Y L) ≤ budget Y C n * 2^s := by
  have hz' : bits Z ≤ C * (s+1)^2 := by
    rw [card_bits] at hz
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hz
  simp only [Macro, bits_prod, markerFreq_bits, Digits, Tests, Grid, bits_fun, Digit,
    Test, Stage, Slot, Fintype.card_prod, Fintype.card_fin, Fintype.card_sum, A.bits_L]
  rw [← add_assoc]
  exact macro_bound s _ _ _ _ n hz'

def exceptional (n : ℕ) (k : Test s Y) : Finset (Macro s n Y L × (Y × Z)) :=
  univ.filter fun z => (z.1.2.2 k).1 = A.ins z.2

def bad (n : ℕ) : Finset (Macro s n Y L × (Y × Z)) :=
  univ.biUnion (A.exceptional n)

theorem exceptional_size (n : ℕ) (k : Test s Y) :
    Fintype.card L * (A.exceptional n k).card ≤ Fintype.card (Macro s n Y L × (Y × Z)) := by
  let t (a : L) : Macro s n Y L × (Y × Z) := ((0,0,fun _ ↦ (a,0)),0)
  let f (z : L × A.exceptional n k) := z.2.val + t z.1
  have hf : Function.Injective f := by
    rintro ⟨a,⟨z,hz⟩⟩ ⟨b,⟨w,hw⟩⟩ h
    change z + t a = w + t b at h
    have hμ : z.2 = w.2 := by simpa [t] using congrArg Prod.snd h
    have he : (z.1.2.2 k).1 + a = (w.1.2.2 k).1 + b :=
      congrArg (fun x => (x.1.2.2 k).1) h
    have hz' : (z.1.2.2 k).1 = A.ins z.2 := (mem_filter.mp hz).2
    have hw' : (w.1.2.2 k).1 = A.ins w.2 := (mem_filter.mp hw).2
    rw [hz', hw', hμ] at he
    have hab := add_left_cancel he
    subst b
    exact Prod.ext rfl (Subtype.ext (add_right_cancel h))
  simpa only [Fintype.card_prod, Fintype.card_coe] using Fintype.card_le_of_injective f hf

theorem bad_size (n : ℕ) :
    Fintype.card L * (A.bad n).card ≤
      Fintype.card (Test s Y) * Fintype.card (Macro s n Y L × (Y × Z)) := by
  unfold bad
  refine (Nat.mul_le_mul_left _ card_biUnion_le).trans ?_
  rw [mul_sum]
  exact (sum_le_sum fun k _ ↦ A.exceptional_size n k).trans_eq (by simp)

theorem rare [Fintype B] (C n : ℕ) :
    Fintype.card (MarkerFreq s) * (A.bad n).card ≤
      budget Y C n * Fintype.card (Macro s n Y L × (Y × Z)) := by
  have ht : Fintype.card (Test s Y) ≤ budget Y C n * 2^s := by
    simp only [Test, Fintype.card_sum, Slot, Fintype.card_fin]
    have hs : s+1 ≤ 2^s := Nat.lt_two_pow_self
    have hy : Fintype.card Y ≤ Fintype.card Y * 2^s := Nat.le_mul_of_pos_right _ (by positivity)
    have h : Fintype.card Y + 1 ≤ budget Y C n := by unfold budget; omega
    exact (show _ ≤ (Fintype.card Y + 1) * 2^s by rw [add_mul, one_mul]; omega).trans
      (Nat.mul_le_mul_right _ h)
  have hl : 2^s * 2^s ≤ Fintype.card L := by
    rw [card_bits, A.bits_L, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [markerFreq_card]
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := L))
  calc
    _ = 2^s * (Fintype.card L * (A.bad n).card) := by ring
    _ ≤ 2^s * (Fintype.card (Test s Y) * Fintype.card (Macro s n Y L × (Y × Z))) :=
      Nat.mul_le_mul_left _ (A.bad_size n)
    _ ≤ 2^s * ((budget Y C n * 2^s) * Fintype.card (Macro s n Y L × (Y × Z))) := by
      gcongr
    _ = (2^s * 2^s) * (budget Y C n * Fintype.card (Macro s n Y L × (Y × Z))) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hl

end Room
end Equilateral.Higher.Isolation
