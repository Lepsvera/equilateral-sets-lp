import Equilateral.HigherPackets
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.BigOperators.Fin

/-!
# A product of three-valued factors

For each order in a finite list below `p/2`, a single three-valued factor
kills that order. Keeping the positions positive permits Taylor expansion at
all sufficiently small ratios. The head has mass one at position one.
-/

noncomputable section
open Finset Set Filter
open scoped Classical Topology
namespace Equilateral.Higher

lemma prod_rpow {ι : Type} (s : Finset ι) (x : ι → ℝ) (hx : ∀ i, 0 < x i) (p : ℝ) :
    (∏ i ∈ s, x i) ^ p = ∏ i ∈ s, x i ^ p := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi, Real.mul_rpow (hx i).le
      (prod_nonneg (fun i _ ↦ (hx i).le)), ih]

/-- Distinct, strictly positive exponents sufficient for all cancellations. -/
def orders (p : ℝ) (m : ℕ) : Finset ℝ :=
  ((range (m+1)).image (fun j : ℕ ↦ min (j : ℝ) (p - j))).erase 0

lemma order_range {p : ℝ} {m r : ℕ} (hr : 2 * (r : ℝ) < p)
    (hs : p < 2 * (r : ℝ) + 2) (hm : (m : ℝ) ≤ p) (v : orders p m) :
    0 < v.val ∧ v.val < p / 2 := by
  obtain ⟨v, hv⟩ := v
  obtain ⟨hv, hmem⟩ := mem_erase.mp hv
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hmem
  have hjm : (j : ℝ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hj)
  constructor
  · exact lt_of_le_of_ne (le_min (Nat.cast_nonneg j) (by linarith)) hv.symm
  · rcases Nat.lt_or_ge r j with h | h
    · have h' : (r : ℝ) + 1 ≤ j := by exact_mod_cast h
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    · have h' : (j : ℝ) ≤ r := by exact_mod_cast h
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)

lemma order_one {p : ℝ} {m : ℕ} (hp : 2 ≤ p) (hm : 1 ≤ m) : (1 : ℝ) ∈ orders p m := by
  refine mem_erase.mpr ⟨one_ne_zero, mem_image.mpr ⟨1, mem_range.mpr (by omega), ?_⟩⟩
  push_cast
  exact min_eq_left (by linarith)

/-- We use weights `1,-J,J-1` and solve one real equation in each factor. -/
def weight (J : ℝ) (a : Fin 3) : ℝ := if a = 0 then 1 else if a = 1 then -J else J - 1

def posn (J v : ℝ) (a : Fin 3) : ℝ :=
  if a = 0 then 1 else if a = 1 then (2/J) ^ v⁻¹ else (1/(J-1)) ^ v⁻¹

@[simp] lemma posn_zero (J v : ℝ) : posn J v 0 = 1 := by simp [posn]
@[simp] lemma weight_zero (J : ℝ) : weight J 0 = 1 := by simp [weight]

lemma posn_pos {J : ℝ} (hJ : 2 ≤ J) (v : ℝ) (a : Fin 3) : 0 < posn J v a := by
  have : 0 < J - 1 := by linarith
  have : 0 < J := by linarith
  unfold posn
  split_ifs <;> positivity

lemma posn_off {J v : ℝ} (hJ : 2 ≤ J) (hv : 0 < v) {a : Fin 3} (ha : a ≠ 0) :
    posn J v a ≤ (2/J) ^ v⁻¹ := by
  rw [posn, ite_eq_right ha]
  split
  · exact le_rfl
  have h₁ : 0 < J - 1 := by linarith
  have h₂ : 0 < J := by linarith
  refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
  rw [div_le_div_iff₀ h₁ h₂]
  linarith

lemma weight_mass (J : ℝ) : ∑ a, weight J a = 0 := by
  norm_num [Fin.sum_univ_succ, weight]
  ring

lemma weight_cancel {J v : ℝ} (hJ : 2 ≤ J) (hv : 0 < v) :
    ∑ a, weight J a * posn J v a ^ v = 0 := by
  have h₁ : 0 < J - 1 := by linarith
  have h₂ : 0 < J := by linarith
  rw [Fin.sum_univ_three]
  change 1 * (1 : ℝ)^v + -J * ((2/J)^v⁻¹)^v + (J-1) * ((1/(J-1))^v⁻¹)^v = 0
  rw [Real.one_rpow, Real.rpow_inv_rpow (show 0 ≤ 2/J by positivity) hv.ne',
    Real.rpow_inv_rpow (show 0 ≤ 1/(J-1) by positivity) hv.ne']
  field_simp
  ring

variable {ι : Type} [Fintype ι]

/-- The atoms obtained by multiplying positions of independent factors. -/
def productPacket (v : ι → ℝ) {J : ℝ} (hJ : 2 ≤ J) : Packet (ι → Fin 3) where
  w a := ∏ i, weight J (a i)
  x a := ∏ i, posn J (v i) (a i)
  pos a := prod_pos (fun i _ ↦ posn_pos hJ (v i) (a i))

@[simp] lemma product_x_zero (v : ι → ℝ) {J : ℝ} (hJ : 2 ≤ J) :
    (productPacket v hJ).x 0 = 1 := by simp [productPacket]
@[simp] lemma product_w_zero (v : ι → ℝ) {J : ℝ} (hJ : 2 ≤ J) :
    (productPacket v hJ).w 0 = 1 := by simp [productPacket]

variable [DecidableEq ι]

lemma factor_moment (v : ι → ℝ) {J : ℝ} (hJ : 2 ≤ J) (s : ℝ) :
    (productPacket v hJ).moment s = ∏ i, ∑ a, weight J a * posn J (v i) a ^ s := by
  rw [Fintype.prod_sum, Packet.moment]
  refine sum_congr rfl fun a _ ↦ ?_
  simp only [productPacket, prod_mul_distrib]
  rw [prod_rpow _ _ (fun i ↦ posn_pos hJ (v i) (a i))]

lemma mass_product [Nonempty ι] (v : ι → ℝ) {J : ℝ} (hJ : 2 ≤ J) :
    (productPacket v hJ).moment 0 = 0 := by
  rw [factor_moment]
  simp [weight_mass]

lemma product_cancels {p : ℝ} {m : ℕ} (hp : 2 ≤ p) (hm' : 1 ≤ m) (hm : (m : ℝ) ≤ p)
    {J : ℝ} (hJ : 2 ≤ J) :
    (productPacket (fun v : orders p m ↦ v.val) hJ).Cancels p m := by
  let : Nonempty (orders p m) := ⟨⟨1, order_one hp hm'⟩⟩
  intro j hj
  let s := min (j : ℝ) (p - j)
  have hs : (productPacket (fun v : orders p m ↦ v.val) hJ).moment s = 0 := by
    by_cases h : s = 0
    · rw [h, mass_product]
    have hs' : 0 < s := lt_of_le_of_ne
      (le_min (Nat.cast_nonneg _) (sub_nonneg.mpr ((Nat.cast_le.mpr hj).trans hm))) (Ne.symm h)
    have hmem : s ∈ orders p m := mem_erase.mpr
      ⟨h, mem_image.mpr ⟨j, mem_range.mpr (by omega), rfl⟩⟩
    rw [factor_moment]
    exact prod_eq_zero (mem_univ (⟨s,hmem⟩ : orders p m)) (weight_cancel hJ hs')
  rcases min_choice (j : ℝ) (p - j) with h|h
  · left; simpa only [s, h] using hs
  · right; simpa only [s, h] using hs


/-- One quantity controls both the weighted tail and the physical table's
total `p`-power off the head. -/
def tail (p v J : ℝ) : ℝ := J * ((2/J) ^ v⁻¹) ^ (p/2)

lemma tail_nonneg (p v : ℝ) {J : ℝ} (hJ : 2 ≤ J) : 0 ≤ tail p v J := by
  have : 0 < J := by linarith
  unfold tail
  positivity

lemma tail_zero {p v : ℝ} (h : 0 < v ∧ v < p/2) :
    Tendsto (tail p v) atTop (𝓝 0) := by
  let e := v⁻¹ * (p/2)
  have he : 1 < e := by
    rw [show e = (p/2)/v by unfold e; ring, one_lt_div h.1]
    exact h.2
  have ht := (tendsto_rpow_neg_atTop (sub_pos.mpr he)).const_mul ((2:ℝ) ^ e)
  rw [mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with J hJ
  rw [tail, ← Real.rpow_mul (by positivity), Real.div_rpow (by norm_num : (0:ℝ) ≤ 2) hJ.le]
  change (2:ℝ)^e * J ^ (-(e-1)) = J * ((2:ℝ)^e / J ^ e)
  rw [neg_sub, Real.rpow_sub hJ, Real.rpow_one]
  ring

/-- A common upper bound on two products of independent factors. -/
def cap (p B : ℝ) (v : ι → ℝ) (J : ℝ) : ℝ :=
  ∏ i, (1 + 2 * tail p (v i) J + (B * tail p (v i) J) ^ 2)

omit [DecidableEq ι] in
lemma cap_one {p : ℝ} (B : ℝ) {v : ι → ℝ} (hv : ∀ i, 0 < v i ∧ v i < p/2) :
    Tendsto (cap p B v) atTop (𝓝 1) := by
  have h (i : ι) (_ : i ∈ Finset.univ) :
      Tendsto (fun J ↦ 1 + 2 * tail p (v i) J + (B * tail p (v i) J) ^ 2)
        atTop (𝓝 1) := by
    have h' := tail_zero (hv i)
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add (h'.const_mul 2) |>.add
      ((h'.const_mul B).pow 2)
  unfold cap
  simpa using tendsto_finsetProd univ h

lemma product_half {p J : ℝ} (B : ℝ) (hp : 0 < p) (hJ : 2 ≤ J)
    {v : ι → ℝ} (hv : ∀ i, 0 < v i) :
    (productPacket v hJ).halfWeight p ≤ cap p B v J := by
  rw [Packet.halfWeight, show (∑ a, |(productPacket v hJ).w a| *
      (productPacket v hJ).x a ^ (p/2)) =
      ∏ i, ∑ a, |weight J a| * posn J (v i) a ^ (p/2) by
    rw [Fintype.prod_sum]
    refine sum_congr rfl fun a _ ↦ ?_
    simp only [productPacket, prod_mul_distrib, abs_prod]
    rw [prod_rpow _ _ (fun i ↦ posn_pos hJ (v i) (a i))]]
  unfold cap
  refine prod_le_prod₀ (fun i _ ↦ sum_nonneg (fun a _ ↦ mul_nonneg (abs_nonneg _)
    (Real.rpow_nonneg (posn_pos hJ (v i) a).le _))) ?_
  intro i _
  have hJ' : 0 < J := by linarith
  have h₁ : 0 < J-1 := by linarith
  have hm := Real.rpow_le_rpow (posn_pos hJ (v i) 2).le
    (posn_off hJ (hv i) (show (2:Fin 3) ≠ 0 by decide)) (half_pos hp).le
  have hn := mul_le_mul (show J-1 ≤ J by linarith) hm
    (Real.rpow_nonneg (posn_pos hJ (v i) 2).le _) hJ'.le
  rw [Fin.sum_univ_three]
  change |(1:ℝ)| * (1:ℝ) ^ (p/2) + |-J| * ((2/J) ^ (v i)⁻¹) ^ (p/2) +
    |J-1| * posn J (v i) 2 ^ (p/2) ≤ _
  rw [abs_one, Real.one_rpow, abs_neg, abs_of_pos hJ', abs_of_pos h₁]
  unfold tail
  linarith [sq_nonneg (B * (J * ((2/J) ^ (v i)⁻¹) ^ (p/2)))]

/-- Once the number of marked directions is large enough, the actual packet
has positive energy bounded away from six and its table has small total cost. -/
lemma product_estimates {p : ℝ} {r m : ℕ}
    (hr : 2 ≤ r) (he : Even r) (hp : 2 * (r:ℝ) < p) (hq : p < 2 * (r:ℝ) + 2)
    (hm : (m:ℝ) ≤ p) (hm' : r ≤ m) (B : ℝ) :
    ∀ᶠ J : ℝ in atTop, ∀ hJ : 2 ≤ J,
      let v := fun u : orders p m ↦ u.val
      let P := productPacket v hJ
      6 < Q p P.atoms P.atoms ∧ cap p B v J ≤ 11/10 := by
  let v := fun u : orders p m ↦ u.val
  have hv : ∀ i, 0 < v i ∧ v i < p/2 := order_range hp hq hm
  obtain ⟨C,hC,hk⟩ := K_half_power hr hp hq
  have ht := cap_one B hv
  have ht' : Tendsto (fun J ↦ K p r 1 1 - C * (cap p B v J ^ 2 - 1))
      atTop (𝓝 (K p r 1 1)) := by
    simpa using tendsto_const_nhds (x := K p r 1 1) |>.sub
      (((ht.pow 2).sub_const 1).const_mul C)
  filter_upwards [ht'.eventually (lt_mem_nhds (K_head hr he hp)),
    ht.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 11/10))] with J hj hcap
  intro hJ
  let P := productPacket v hJ
  have h₂ : 2 ≤ (r : ℝ) := by exact_mod_cast hr
  have hp' : 2 ≤ p := by linarith
  have hc : P.Cancels p r := (product_cancels hp' (by omega : 1 ≤ m) hm hJ).mono hm'
  have herr := (abs_le.mp (P.energy_error hc hk 0 (product_w_zero v hJ) (product_x_zero v hJ))).1
  have hh : 0 ≤ P.halfWeight p := sum_nonneg (fun i _ ↦ mul_nonneg (abs_nonneg _)
    (Real.rpow_nonneg (P.pos i).le _))
  have hhalf : P.halfWeight p ≤ cap p B v J := product_half B (by linarith) hJ (fun i ↦ (hv i).1)
  refine ⟨?_, hcap.le⟩
  change 6 < Q p P.atoms P.atoms
  change 6 < K p r 1 1 - C * (cap p B v J ^ 2 - 1) at hj
  linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh hhalf 2) hC.le]

end Equilateral.Higher
