import Equilateral.LowerStage
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-!
# Blocks of binary stages

A level is the highest position at which two digit words differ. The inverse
block sizes form a summable sequence. Their squares can therefore be used as
edge weights: at each level there are at most one block's worth of neighbors.
-/

noncomputable section
open scoped Classical
open Finset
namespace Equilateral.Lower.Stage

variable {J b : ℕ}

/-- Stages in one block differ only in their low digits. -/
def Same (v : Fin J) (i k : Stage J b) : Prop := ∀ j, v < j → digits i j = digits k j

theorem Same.symm {v : Fin J} {i k : Stage J b} (h : Same v i k) : Same v k i :=
  fun j hj => (h j hj).symm

theorem Same.trans {v : Fin J} {i k l : Stage J b} (h : Same v i k) (h' : Same v k l) :
    Same v i l := fun j hj => (h j hj).trans (h' j hj)

theorem Same.eq_of_res_eq {v : Fin J} {i k : Stage J b} (h : Same v i k)
    (he : res v i = res v k) : i = k := by
  apply digits.injective
  funext j
  rcases le_or_gt j v with hj | hj
  · exact (res_eq_iff v i k).mp he j hj
  · exact h j hj

/-- Replace the residue while preserving every digit above the block. -/
def setRes (v : Fin J) (i : Stage J b) (r : Res b v) : Stage J b :=
  digits.symm fun j => if hj : j ≤ v then r ⟨j.val, Nat.lt_succ_of_le hj⟩ else digits i j

theorem digits_setRes (v : Fin J) (i : Stage J b) (r : Res b v) (j : Fin J) :
    digits (setRes v i r) j =
      if hj : j ≤ v then r ⟨j.val, Nat.lt_succ_of_le hj⟩ else digits i j := by
  rw [setRes, Equiv.apply_symm_apply]

theorem same_setRes (v : Fin J) (i : Stage J b) (r : Res b v) : Same v i (setRes v i r) := by
  intro j hj
  rw [digits_setRes]
  simp [hj.not_ge]

@[simp] theorem res_setRes (v : Fin J) (i : Stage J b) (r : Res b v) :
    res v (setRes v i r) = r := by
  funext j
  unfold res
  rw [digits_setRes]
  rw [dite_eq_left (lowerIndex_le v j)]
  rfl

theorem Same.setRes_res {v : Fin J} {i k : Stage J b} (h : Same v i k) :
    setRes v i (res v k) = k :=
  ((same_setRes v i _).symm.trans h).eq_of_res_eq (res_setRes ..)

@[simp] theorem setRes_self (v : Fin J) (i : Stage J b) : setRes v i (res v i) = i :=
  (show Same v i i from fun _ _ => rfl).setRes_res

theorem setRes_inj (v : Fin J) (i : Stage J b) : Function.Injective (setRes v i) := by
  intro r s h
  simpa using congrArg (res v) h

/-- Number of possible residues through a position. -/
def width (b : ℕ) (j : Fin J) := (2^b)^(j.val + 1)

/-- The reciprocal width is the basic level weight. -/
def frac (b : ℕ) (j : Fin J) : ℝ := (width b j : ℝ)⁻¹

theorem width_pos (b : ℕ) (j : Fin J) : 0 < width b j := by unfold width; positivity

theorem frac_pos (b : ℕ) (j : Fin J) : 0 < frac b j := by
  exact inv_pos.mpr (by exact_mod_cast width_pos b j)

theorem frac_le (b : ℕ) (j : Fin J) : frac b j ≤ 1 := by
  have h : (1 : ℝ) ≤ width b j := by exact_mod_cast width_pos b j
  exact inv_le_one_of_one_le₀ h

theorem frac_anti (b : ℕ) : Antitone (frac (J := J) b) := by
  intro j k hjk
  apply inv_anti₀ (b := (width b j : ℝ)) (by exact_mod_cast width_pos b j)
  exact_mod_cast (show width b j ≤ width b k from Nat.pow_le_pow_right (show 0 < 2^b by positivity) (Nat.add_le_add_right hjk 1))

theorem sum_frac (hb : 0 < b) : ∑ j : Fin J, frac b j ≤ 1 := by
  let z : ℝ := ((2:ℝ)^b)⁻¹
  have hz : 0 < z := by unfold z; positivity
  have hz2 : 2 * z ≤ 1 := by
    have h : (2 : ℝ) ≤ 2 ^ b := le_self_pow₀ (by norm_num) hb.ne'
    unfold z
    rw [← div_eq_mul_inv]
    exact div_le_one_of_le₀ h (by positivity)
  have aux (n : ℕ) : ∑ j ∈ range n, z ^ (j+1) ≤ 1 - z ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, pow_succ]
      nlinarith [mul_le_mul_of_nonneg_left hz2 (pow_nonneg hz.le n)]
  have h := (aux J).trans (sub_le_self _ (pow_nonneg hz.le J))
  rw [← Fin.sum_univ_eq_sum_range] at h
  simpa only [frac, width, Nat.cast_pow, Nat.cast_ofNat, z, inv_pow] using h

variable [NeZero J] {i k l : Stage J b}

private def diff (i k : Stage J b) := univ.filter fun j => digits i j ≠ digits k j

omit [NeZero J] in
private theorem diff_nonempty (h : i ≠ k) : (diff i k).Nonempty := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp (digits.injective.ne h)
  exact ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩

/-- The value at equal stages is a harmless convention. -/
def level (i k : Stage J b) : Fin J :=
  if h : i ≠ k then (diff i k).max' (diff_nonempty h) else 0

theorem differ (h : i ≠ k) : digits i (level i k) ≠ digits k (level i k) := by
  have hm : level i k ∈ diff i k := by
    rw [level, dite_eq_left h]
    exact max'_mem (diff i k) (diff_nonempty h)
  exact (mem_filter.mp hm).2

theorem le_level {j : Fin J} (h : digits i j ≠ digits k j) : j ≤ level i k := by
  have hik : i ≠ k := fun e => h (e ▸ rfl)
  unfold level
  rw [dite_eq_left hik]
  exact le_max' (diff i k) j (mem_filter.mpr ⟨mem_univ _, h⟩)

theorem same_level (i k : Stage J b) : Same (level i k) i k := by
  intro j hj
  by_contra he
  exact hj.not_ge (le_level he)

theorem level_eq_of_differ {j : Fin J} (hd : digits i j ≠ digits k j) (hs : Same j i k) :
    level i k = j := by
  have hik : i ≠ k := fun e => hd (e ▸ rfl)
  exact le_antisymm (le_of_not_gt (fun h => differ hik (hs _ h))) (le_level hd)

theorem level_comm (i k : Stage J b) : level i k = level k i := by
  by_cases h : i = k
  · rw [h]
  exact (level_eq_of_differ (differ h).symm (same_level i k).symm).symm

theorem same_iff (v : Fin J) (h : i ≠ k) : Same v i k ↔ level i k ≤ v := by
  constructor
  · intro hs
    exact le_of_not_gt (fun hl => differ h (hs _ hl))
  · intro hl j hj
    exact same_level i k j (hl.trans_lt hj)

/-- Replacing one endpoint by a member of a strictly smaller block preserves
the level of an edge. -/
theorem level_stable (h : i ≠ k) (hl : level i l < level i k) :
    l ≠ k ∧ level l k = level i k ∧ digits l (level i k) = digits i (level i k) := by
  have he := same_level i l _ hl
  have hd : digits l (level i k) ≠ digits k (level i k) := he ▸ differ h
  have hs : Same (level i k) l k := fun j hj =>
    (same_level i l _ (hl.trans hj)).symm.trans (same_level i k _ hj)
  exact ⟨fun e => hd (e ▸ rfl), level_eq_of_differ hd hs, he.symm⟩

/-- The level of a pair of residues is independent of the high digits. -/
def pairLevel (v : Fin J) (r s : Res b v) : Fin J :=
  level (setRes v 0 r) (setRes v 0 s)

theorem pairLevel_res {v : Fin J} (hs : Same v i k) (h : i ≠ k) :
    pairLevel v (res v i) (res v k) = level i k := by
  have hl := (same_iff v h).mp hs
  have low (t : Stage J b) (j : Fin J) (hj : j ≤ v) :
      digits (setRes v 0 (res v t)) j = digits t j :=
    (res_eq_iff ..).mp (res_setRes ..) _ hj
  apply level_eq_of_differ
  · rw [low i _ hl, low k _ hl]
    exact differ h
  · intro j hj
    rcases le_or_gt j v with h' | h'
    · rw [low i j h', low k j h']
      exact same_level i k j hj
    · exact ((same_setRes v 0 _).symm.trans (same_setRes v 0 _)) j h'

theorem pairLevel_comm (v : Fin J) (r s : Res b v) : pairLevel v r s = pairLevel v s r :=
  level_comm _ _

omit [NeZero J] in
/-- The size of any set contained in one block. -/
theorem width_bound (v : Fin J) (i : Stage J b) (s : Finset (Stage J b))
    (hs : ∀ k ∈ s, Same v i k) : s.card ≤ width b v := by
  have h : s.card ≤ (univ : Finset (Res b v)).card := by
    apply card_le_card_of_injOn (res v) (fun _ _ => mem_univ _)
    intro k hk l hl he
    exact ((hs k hk).symm.trans (hs l hl)).eq_of_res_eq he
  simpa [width] using h

/-- Uniform summation over all nontrivial edges incident to a stage. -/
theorem sum_level_le (hb : 0 < b) (i : Stage J b) (s : Finset (Stage J b))
    {M : ℝ} (hM : 0 ≤ M) (f : Stage J b → ℝ)
    (hf : ∀ k ∈ s, f k ≤ M * (frac b (level i k)) ^ 2) : ∑ k ∈ s, f k ≤ M := by
  rw [← sum_fiberwise s (level i) f]
  calc
    _ ≤ ∑ j : Fin J, M * frac b j := by
      refine sum_le_sum fun j _ => ?_
      let t := s.filter (fun k => level i k = j)
      have hw := width_bound j i t (fun k hk => by
        rw [← (mem_filter.mp hk).2]
        exact same_level i k)
      have hpos : (0 : ℝ) < width b j := by exact_mod_cast width_pos b j
      calc
        _ ≤ ∑ _k ∈ t, M * frac b j ^ 2 := by
          refine sum_le_sum fun k hk => ?_
          rw [← (mem_filter.mp hk).2]
          exact hf k (mem_filter.mp hk).1
        _ = t.card * (M * frac b j ^ 2) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ (width b j : ℝ) * (M * frac b j ^ 2) := by gcongr
        _ = M * frac b j := by unfold frac; field_simp
    _ ≤ M := by rw [← mul_sum]; exact mul_le_of_le_one_right hM (sum_frac hb)

theorem sum_pairLevel_le (hb : 0 < b) (v : Fin J) (r : Res b v) :
    (∑ s : Res b v, if r = s then 0 else frac b (pairLevel v r s) ^ 2) ≤ 1 := by
  let S := (univ : Finset (Res b v)).erase r
  let f : Stage J b → ℝ := fun k => frac b (level (setRes v 0 r) k) ^ 2
  have hsum := sum_level_le hb (setRes v 0 r) (S.image (setRes v 0)) zero_le_one f
    (fun _ _ => le_of_eq (one_mul _).symm)
  rw [sum_image (setRes_inj _ _).injOn] at hsum
  rw [← add_sum_erase _ _ (mem_univ r)]
  simp only [ite_true, zero_add]
  refine le_trans (le_of_eq (sum_congr rfl fun s hs => ?_)) hsum
  rw [ite_eq_right (mem_erase.mp hs).1.symm]
  rfl

end Equilateral.Lower.Stage
