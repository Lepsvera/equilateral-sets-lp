import Equilateral.HigherSelector

/-!
# Size and cost of the binary selectors

The chart cost is a geometric sum, while each mask costs at most an
exponential in the distance to its stage.
-/

noncomputable section
open Finset
open scoped Classical
namespace Equilateral.Higher.Selector

variable {u s : ℕ} {j : ChartIdx s} {i : Stage s}

lemma size_words (u s : ℕ) :
    Fintype.card (Words u s) ≤ 2 ^ (2 * (u+1) * (s+1)^2) := by
  rw [Fintype.card_pi]
  calc
    _ ≤ ∏ _k : Slot s, 2 ^ (2 * (u+1) * (s+1)) := by
      apply prod_le_prod; intro k _
      rw [card_word, show 4 = (2:ℕ)^2 from rfl, ← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by nlinarith [k.isLt])
    _ = _ := by
      rw [prod_const,card_univ,Fintype.card_fin,← pow_mul]
      ring_nf

lemma class_weight (u : ℕ) (k : Slot s) :
    (modulus k.succ : ℝ) * (q u k)⁻¹ =
    (4:ℝ)⁻¹ ^ u * (1/2:ℝ)^(k.val+1) := by
  rw [modulus,Fin.val_succ,Nat.cast_pow,Nat.cast_ofNat,q_eq,
    show u + 1 + k.val = u + (k.val + 1) by omega,
    pow_add (4:ℝ), mul_inv, ← inv_pow, ← inv_pow]
  rw [mul_left_comm, ← mul_pow]
  norm_num

lemma class_sum (u s : ℕ) :
    (∑ k : Slot s, (modulus k.succ : ℝ) * (q u k)⁻¹) ≤ (4:ℝ)⁻¹ ^ u := by
  simp only [class_weight, ← mul_sum]
  have h : (∑ k : Slot s, (1/2:ℝ)^(k.val+1)) ≤ 1 :=
    (lag_sum (by norm_num : (0:ℝ) ≤ 1/2) le_rfl (fun k : Slot s ↦ k.val+1)
      (fun _ _ _ _ he ↦ Fin.ext (Nat.succ.inj he)) (fun _ _ ↦ Nat.succ_pos _)).trans
        (by norm_num)
  exact mul_le_of_le_one_right (by positivity) h

lemma upper_sum (u : ℕ) (j : ChartIdx s) :
    (∑ k : Upper j, (q u k.val)⁻¹) ≤ (4:ℝ)⁻¹ ^ u := by
  have he : (∑ k : Upper j, (q u k.val)⁻¹) =
      ∑ k ∈ univ.filter (upper j), (q u k)⁻¹ := by
    rw [sum_subtype (p := upper j) _ (by simp)]
  rw [he]
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) ?_).trans
    (le_trans ?_ (class_sum u s))
  · intro k _ _; exact inv_nonneg.mpr (q_pos u k).le
  · exact sum_le_sum fun k _ ↦ le_mul_of_one_le_left
      (inv_nonneg.mpr (q_pos u k).le) (by exact_mod_cast modulus_pos k.succ)

lemma class_cost (u s : ℕ) :
    (∑ j : ChartIdx s, modulus j * Fintype.card ((schedule u s).support j))
      ≤ 2 * Fintype.card (Words u s) := by
  rw [Fin.sum_univ_succ,card_support_zero]
  have hz : modulus (0 : ChartIdx s) = 1 := rfl
  rw [hz,one_mul]
  let N := (Fintype.card (Words u s) : ℝ)
  have he (k : Slot s) :
      (modulus k.succ : ℝ) * Fintype.card ((schedule u s).support k.succ) =
        (modulus k.succ : ℝ) * (q u k)⁻¹ * N := by
    have hn : (Fintype.card ((schedule u s).support k.succ) : ℝ) * q u k = N := by
      unfold N q; exact_mod_cast card_support_succ u k
    rw [← hn]
    have hq := q_pos u k
    field_simp
  have h : (∑ k : Slot s, (modulus k.succ : ℝ) * Fintype.card
      ((schedule u s).support k.succ)) ≤ N := by
    simp only [he,← sum_mul]
    exact mul_le_of_le_one_left (by unfold N; positivity) ((class_sum u s).trans
      (pow_le_one₀ (by norm_num) (by norm_num)))
  unfold N at h
  have h' : (∑ k : Slot s, modulus k.succ * Fintype.card
      ((schedule u s).support k.succ)) ≤ Fintype.card (Words u s) := by exact_mod_cast h
  exact (add_le_add_right h' _).trans_eq (two_mul _).symm

lemma upper_card (u : ℕ) (j : ChartIdx s) :
    Fintype.card (Upper j) ≤ Fintype.card ((schedule u s).support j) := by
  let t (k : Slot s) : Axis u k := (fun _ ↦ 1,0)
  have ht (k : Slot s) : t k ≠ 0 := by
    intro h
    have he := congrFun (congrArg Prod.fst h) ⟨0,by omega⟩
    exact one_ne_zero he
  let f (k : Upper j) : Words u s := Pi.single k.val (t k.val)
  have hs (k : Upper j) : f k ∈ (schedule u s).support j := by
    intro l hl
    have hne : l ≠ k.val := by
      rintro rfl; exact upper_not_dropped k.property hl
    exact Pi.single_eq_of_ne hne _
  apply Fintype.card_le_of_injective (fun k ↦ (⟨f k,hs k⟩ : (schedule u s).support j))
  intro k l he
  apply Subtype.ext
  by_contra hne
  have hv : f k k.val = f l k.val := congrFun (congrArg Subtype.val he) _
  rw [show f k k.val = t k.val by simp [f], show f l k.val = 0 from Pi.single_eq_of_ne hne _]
    at hv
  exact ht _ hv

lemma total_cost (u s : ℕ) :
    (∑ j : ChartIdx s, modulus j * (2 * Fintype.card ((schedule u s).support j) +
       Fintype.card (Upper j))) ≤ 6 * Fintype.card (Words u s) := by
  refine le_trans (b := 3 * ∑ j : ChartIdx s, modulus j *
    Fintype.card ((schedule u s).support j)) ?_ (by linarith [class_cost u s])
  rw [mul_sum]
  refine sum_le_sum fun j _ ↦ ?_
  rw [mul_left_comm 3]
  exact Nat.mul_le_mul_left _ (by linarith [upper_card u j])

def base (u : ℕ) : ℝ := ((4:ℝ)^(u+1))^3

lemma base_pos (u : ℕ) : 0 < base u := by unfold base; positivity

lemma q_bound (u : ℕ) (k : Slot s) :
    q u k ≤ ((4:ℝ) ^ (u+1)) ^ (2 ^ k.val) := by
  rw [q_eq,← pow_mul]
  apply pow_le_pow_right₀ (by norm_num)
  have h := Nat.lt_two_pow_self (n := k.val)
  nlinarith

lemma frame_bound (u : ℕ) (r : Old j i) (b : Bool) :
    (∏ k ∈ frame r b, q u k) ≤ base u ^ gap r := by
  refine (prod_le_prod₀ (fun k _ ↦ (q_pos u k).le) (fun k _ ↦ q_bound u k)).trans ?_
  rw [prod_pow_eq_pow_sum,base,← pow_mul ((4:ℝ)^(u+1)) 3]
  exact pow_le_pow_right₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4)) (frame_weight r b)

end Equilateral.Higher.Selector
