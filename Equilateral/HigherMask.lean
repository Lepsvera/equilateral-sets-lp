import Equilateral.HigherRows
import Equilateral.HigherProfile
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.ModEq

/-!
# Signed binary masks

For an earlier stage in the same class, its distance d is a positive multiple
of 2^j. The nonzero bits of 2d then lie strictly above j. A single change at
bit j yields a second, disjoint physical pattern with the opposite Fourier sign.
-/

noncomputable section
open Finset
open scoped Classical
namespace Equilateral.Higher.Selector
open StageRows

variable {s : ℕ} {j : ChartIdx s} {i : Stage s}

def modulus (j : ChartIdx s) := 2 ^ j.val

lemma modulus_pos (j : ChartIdx s) : 0 < modulus j := by unfold modulus; positivity

abbrev Old (j : ChartIdx s) (i : Stage s) := ↥(prior (modulus j) i)
abbrev Piece (j : ChartIdx s) (i : Stage s) := Option (Old j i × Bool)

def gap (r : Old j i) := i.val - r.val.val

lemma gap_pos (r : Old j i) : 0 < gap r :=
  Nat.sub_pos_of_lt (mem_prior.mp r.property).1

lemma gap_small (r : Old j i) : gap r < 2 ^ s :=
  (Nat.sub_le _ _).trans_lt i.isLt

lemma gap_dvd (r : Old j i) : modulus j ∣ gap r :=
  (Nat.modEq_iff_dvd' (show r.val.val ≤ i.val from
    (mem_prior.mp r.property).1.le)).mp (mem_prior.mp r.property).2

lemma gap_lower (r : Old j i) : modulus j ≤ gap r :=
  Nat.le_of_dvd (gap_pos r) (gap_dvd r)

lemma gap_injective (j : ChartIdx s) (i : Stage s) : Function.Injective (@gap s j i) := by
  intro r t he
  apply Subtype.ext
  apply Fin.ext
  have hr := (mem_prior.mp r.property).1
  have ht := (mem_prior.mp t.property).1
  unfold gap at he
  omega

def pivot (r : Old j i) : Slot s :=
  ⟨j.val, by
    have h : 2 ^ j.val < 2 ^ s := (gap_lower r).trans_lt (gap_small r)
    exact Nat.lt_succ_of_lt (lt_of_not_ge fun he ↦
      h.not_ge (Nat.pow_le_pow_right (by decide) he))⟩

def bits (r : Old j i) : Finset (Slot s) :=
  univ.filter fun k ↦ k.val ∈ (2 * gap r).bitIndices

lemma above_bit {r : Old j i} {k : Slot s} (hk : k ∈ bits r) : j.val < k.val := by
  have h := (mem_filter.mp hk).2
  obtain ⟨t,ht⟩ := gap_dvd r
  have he : 2 * gap r = 2 ^ (j.val+1) * t := by
    rw [ht, modulus, pow_succ]; ring
  rw [he, Nat.bitIndices_two_pow_mul] at h
  obtain ⟨a,_,ha⟩ := List.mem_map.mp h
  omega

lemma pivot_not_mem (r : Old j i) : pivot r ∉ bits r := fun h ↦
  (lt_irrefl j.val) (above_bit h)

def weight (m : Finset (Slot s)) := ∑ k ∈ m, 2 ^ k.val

lemma bits_weight (r : Old j i) : weight (bits r) = 2 * gap r := by
  have he : (bits r).image Fin.val = (2 * gap r).bitIndices.toFinset := by
    ext k
    rw [mem_image,List.mem_toFinset]
    constructor
    · rintro ⟨k,hk,rfl⟩
      exact (mem_filter.mp hk).2
    · intro hk
      have hl : k < s + 1 := by
        by_contra! hge
        have hh := Nat.two_pow_le_of_mem_bitIndices hk
        have hb := Nat.pow_le_pow_right (show 0 < 2 by decide) hge
        rw [pow_succ] at hb
        have := gap_small r
        omega
      exact ⟨⟨k,hl⟩, mem_filter.mpr ⟨mem_univ _,hk⟩,rfl⟩
  unfold weight
  rw [← sum_image (f := fun k : ℕ ↦ 2^k) (g := Fin.val) Fin.val_injective.injOn,he,
    List.sum_toFinset _ Nat.bitIndices_nodup, Nat.sum_map_two_pow_bitIndices]

def sign (b : Bool) : ℝ := if b then -1 else 1

def frame (r : Old j i) (b : Bool) :=
  if (-1 : ℝ) ^ (bits r).card = sign b then bits r else insert (pivot r) (bits r)

lemma frame_sign (r : Old j i) (b : Bool) :
    (-1 : ℝ) ^ (frame r b).card = sign b := by
  unfold frame
  split_ifs with h
  · exact h
  · rw [card_insert_of_notMem (pivot_not_mem r),pow_succ]
    rcases neg_one_pow_eq_or ℝ (bits r).card with he|he <;>
      cases b <;> norm_num [sign,he] at *

lemma frame_above {r : Old j i} {b : Bool} {k : Slot s} (hk : k ∈ frame r b) :
    upper j k := by
  unfold frame at hk
  split_ifs at hk
  · exact (above_bit hk).le
  · rcases mem_insert.mp hk with rfl|hk
    · exact le_rfl
    · exact (above_bit hk).le

lemma frame_weight (r : Old j i) (b : Bool) : weight (frame r b) ≤ 3 * gap r := by
  unfold frame
  split_ifs
  · rw [bits_weight]; omega
  · have hb := bits_weight r
    have hd := gap_lower r
    unfold weight at *
    rw [sum_insert (pivot_not_mem r),hb]
    change 2 ^ j.val + 2 * gap r ≤ _
    unfold modulus at hd
    omega

lemma frame_filter (r : Old j i) (b : Bool) :
    (frame r b).filter (fun k ↦ j.val < k.val) = bits r := by
  ext k
  rw [mem_filter]
  unfold frame
  split_ifs
  · exact and_iff_left_of_imp above_bit
  · rw [mem_insert]
    constructor
    · rintro ⟨rfl|hk,h⟩
      · exact False.elim (lt_irrefl j.val h)
      · exact hk
    · intro hk; exact ⟨Or.inr hk,above_bit hk⟩

lemma frame_nonempty (r : Old j i) (b : Bool) : frame r b ≠ ∅ := by
  intro h
  have ht := frame_filter r b
  rw [h,filter_empty] at ht
  have hb := bits_weight r
  rw [← ht,weight,sum_empty] at hb
  have := gap_pos r
  omega

def cover (e : Piece j i) : Finset (Slot s) :=
  match e with
  | none => ∅
  | some (r,b) => frame r b

lemma cover_upper (e : Piece j i) {k : Slot s} (hk : k ∈ cover e) : upper j k := by
  rcases e with _|⟨r,b⟩
  · simp [cover] at hk
  · exact frame_above hk

lemma cover_injective (j : ChartIdx s) (i : Stage s) :
    Function.Injective (@cover s j i) := by
  rintro (_|⟨r,b⟩) (_|⟨t,c⟩) h
  · rfl
  · exact False.elim (frame_nonempty t c h.symm)
  · exact False.elim (frame_nonempty r b h)
  · change frame r b = frame t c at h
    have hr := bits_weight r
    rw [← frame_filter r b, h, frame_filter, bits_weight] at hr
    have hg : gap r = gap t := by omega
    have hb := frame_sign r b
    rw [h,frame_sign] at hb
    have he : b = c := by cases b <;> cases c <;> norm_num [sign] at *
    rw [gap_injective j i hg, he]

end Equilateral.Higher.Selector
