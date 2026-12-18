import Equilateral.HigherStage
import Equilateral.HigherAux
import Equilateral.HigherHistogram

/-!
# Choosing the width and scale ratio

The fixed core determines an absolute radius and the auxiliary payment.
We choose the word width once. All remaining inequalities then hold for
every sufficiently large scale ratio, independently of the chart height.
-/

noncomputable section
open Finset Filter
open scoped Classical Topology
namespace Equilateral.Higher.Selector

variable {Y : Type} [AddCommGroup Y] [Module (ZMod 2) Y] [Fintype Y]
  {p L R : ℝ} {u : ℕ} {D : Core p Y} {W : Charge D}

abbrev value (D : Core p Y) := Q p D.τ D.τ

lemma value_pos (D : Core p Y) : 0 < value D := D.toSeed.energy_pos

lemma shift_nonneg (hp : 0 < p) (hL : 0 < L) (hR : 0 < R) (u : ℕ) :
    0 ≤ shift p L u R := by
  have hc := dipoleConstant_pos hp (by positivity : 0 < 2*L)
  have hl := loss_pos u hR
  unfold shift; positivity

lemma Charge.constant_pos (W : Charge D) (hp : 0 < p) : 0 < W.constant :=
  mul_pos (mul_pos (dipoleConstant_pos hp W.pos) W.pos) W.pos

structure Controls (D : Core p Y) (W : Charge D) (u : ℕ) (L R : ℝ) : Prop where
  hp : 2 ≤ p
  radius : 0 < L
  primary : ∀ v, |D.P v| ≤ L
  reserve : ∀ v, |D.U v| ≤ L
  width : 4 * payment D * (4:ℝ)⁻¹ ^ u ≤ value D
  scale : 2 ≤ R
  loss_le : loss u R ≤ 1/2
  shift_le : (Fintype.card Y : ℝ) * shift p L u R ≤ value D / 2
  core_le : 4 * (2 * stageConstant p L) * R⁻¹ ≤ value D
  extra_le : 4 * W.constant * R⁻¹ ≤ payment D

namespace Controls

variable (H : Controls D W u L R)
include H

lemma p_pos : 0 < p := by linarith [H.hp]
lemma R_one : 1 ≤ R := by linarith [H.scale]
lemma R_pos : 0 < R := zero_lt_one.trans_le H.R_one

lemma shift_sum (G : Finset Y) :
    G.card * shift p L u R ≤ value D / 2 :=
  (mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ G)
    (shift_nonneg H.p_pos H.radius H.R_pos u)).trans H.shift_le

lemma P (γ : Y) : Major L L (row D.P γ) := Major.table H.primary γ
lemma U (γ : Y) : Major L L (row D.U γ) := Major.table H.reserve γ

lemma histogram_margin (n : ℕ) :
    4 * (2 * stageConstant p L + n * W.constant) * R⁻¹ ≤ value D + n * payment D := by
  linarith [H.core_le,mul_le_mul_of_nonneg_left H.extra_le (Nat.cast_nonneg (α := ℝ) n)]

end Controls

theorem exists_controls (D : Core p Y) (W : Charge D) (hp : 2 ≤ p) :
    ∃ u L, ∀ᶠ R in atTop, Controls D W u L R := by
  obtain ⟨v,_,hv⟩ := exists_max_image (univ : Finset (Label Y))
    (fun v ↦ |D.P v| + |D.U v|) univ_nonempty
  let L := |D.P v| + |D.U v| + 1
  have hL : 0 < L := by unfold L; positivity
  have hP (z : Label Y) : |D.P z| ≤ L := by
    unfold L; linarith [hv z (mem_univ z),abs_nonneg (D.U z)]
  have hU (z : Label Y) : |D.U z| ≤ L := by
    unfold L; linarith [hv z (mem_univ z),abs_nonneg (D.P z)]
  have hu : Tendsto (fun u : ℕ ↦ 4 * payment D * (4:ℝ)⁻¹ ^ u) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 4⁻¹) (by norm_num)).const_mul (4 * payment D)
  obtain ⟨u,hu⟩ := (hu.eventually (ge_mem_nhds (value_pos D))).exists
  refine ⟨u,L,?_⟩
  have hinv : Tendsto (fun R : ℝ ↦ R⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hl : Tendsto (loss u) atTop (𝓝 0) := by
    unfold loss
    simpa using hinv.const_mul (base u)
  have hs : Tendsto (fun R ↦ Fintype.card Y * shift p L u R) atTop (𝓝 0) := by
    simpa [shift] using (((hl.const_mul (8*L)).const_mul (dipoleConstant p (2*L))).mul_const
      (8*L)).const_mul (Fintype.card Y : ℝ)
  have hc : Tendsto (fun R : ℝ ↦ 4 * (2 * stageConstant p L) * R⁻¹) atTop (𝓝 0) := by
    simpa using hinv.const_mul (4 * (2 * stageConstant p L))
  have he : Tendsto (fun R : ℝ ↦ 4 * W.constant * R⁻¹) atTop (𝓝 0) := by
    simpa using hinv.const_mul (4 * W.constant)
  filter_upwards [eventually_ge_atTop (2:ℝ),hl.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    hs.eventually (ge_mem_nhds (half_pos (value_pos D))),
    hc.eventually (ge_mem_nhds (value_pos D)),he.eventually (ge_mem_nhds (payment_pos D))]
    with R hR hl hs hc he
  exact ⟨hp,hL,hP,hU,hu,hR,hl,hs,hc,he⟩

end Equilateral.Higher.Selector

end

/-!
## Channels within one residue class

A primary channel and a reserve channel carry the core. There is one
more channel per upper word. This file proves the estimates before the
residue copies are placed on disjoint coordinates.
-/

noncomputable section
open Finset
open scoped Classical
namespace Equilateral.Higher.Selector
open StageRows

variable {Y : Type} [AddCommGroup Y] [Module (ZMod 2) Y] [Fintype Y]
  {s u : ℕ} {p R L : ℝ} {j : ChartIdx s} {D : Core p Y} {W : Charge D} {x : Tuning s}
  {ζ : Words u s}

abbrev Channel (j : ChartIdx s) := Bool ⊕ Upper j

def primary (D : Core p Y) (u : ℕ) (R : ℝ) (j : ChartIdx s) (x : Tuning s) (i : Stage s) :=
  stageTable u p R j x D.P D.P i

def reserve (D : Core p Y) (u : ℕ) (R : ℝ) (j : ChartIdx s) (x : Tuning s) (i : Stage s) :=
  stageTable u p R j x D.U (fun _ ↦ 0) i

def channels (W : Charge D) (u : ℕ) (R : ℝ) (j : ChartIdx s) (x : Tuning s) (i : Stage s) :
    Channel j → Label (Y × Words u s) → ℝ
  | .inl true => primary D u R j x i
  | .inl false => reserve D u R j x i
  | .inr k => auxTable u p D.A D.B W.a k

def coreEnergy (D : Core p Y) (R : ℝ) (j : ChartIdx s) (x : Tuning s) (i : Stage s)
    (γ : Y) (ζ : Words u s) :=
  gram p (primary D u R j x i) (γ,ζ) (γ,ζ) + gram p (reserve D u R j x i) (γ,ζ) (γ,ζ)

lemma channel_energy (W : Charge D) (R : ℝ) (j : ChartIdx s) (x : Tuning s) (i : Stage s)
    (γ : Y) (ζ : Words u s) :
    energy p (channels W u R j x i) γ ζ = coreEnergy D R j x i γ ζ +
      ∑ k : Upper j, gram p (auxTable u p D.A D.B W.a k) (γ,ζ) (γ,ζ) := by
  rw [energy,Fintype.sum_sum_type,Fintype.sum_bool]
  rfl

lemma channel_unsupported (W : Charge D) (R : ℝ) (x : Tuning s) (i : Stage s)
    (γ : Y) (hz : ζ ∉ (schedule u s).support j) (t : Channel j) :
    row (channels W u R j x i t) (γ,ζ) = 0 := by
  rcases t with (_|_)|k
  · exact stage_unsupported _ _ _ _ _ _ i γ hz
  · exact stage_unsupported _ _ _ _ _ _ i γ hz
  · exact aux_unsupported D _ _ γ hz

lemma channel_ordinary (W : Charge D) (hR : 0 < R) (x : Tuning s) (i : Stage s)
    {γ : Y} (hγ : γ ∈ D.good) (hz : (schedule u s).ordinary j ζ) (t : Channel j) :
    dilate (R ^ i.val) (row (channels W u R j x i t) (γ,ζ)) =
      if t = .inl true then adjust p (chartSize u j) (assembled D.τ R (modulus j) x i)
      else 0 := by
  rcases t with (_|_)|k
  · rw [channels,reserve,stage_supported _ _ _ _ _ _ _ _ hz.1,D.zero_regular _ hγ,row_nil]
    simp [corrected,tail_zero]
  · rw [channels,primary,stage_supported _ _ _ _ _ _ _ _ hz.1,D.regular_row _ hγ,
      adjust_dilate,ordinary_primary hR x hz]
    simp
  · rw [channels,aux_regular_off D _ _ hγ ((ordinary_iff.mp hz).2 _ k.property)]
    simp

lemma channel_ortho (W : Charge D) (hp : 0 < p) (hR : 0 < R) (x : Tuning s)
    {γ : Y} (hγ : γ ∈ D.good) (hz : (schedule u s).ordinary j ζ) (i l : Stage s) :
    mixed p (fun t ↦ row (channels W u R j x i t) (γ,ζ))
      (fun t ↦ row (channels W u R j x l t) (γ,ζ)) (R^i.val) (R^l.val) =
      Q p (assembled D.τ R (modulus j) x i) (assembled D.τ R (modulus j) x l) := by
  rw [mixed,sum_eq_single_of_mem (.inl true) (mem_univ _)]
  · simp only [channel_ordinary W hR x _ hγ hz,ite_true,adjust_Q hp (chartSize_pos u j)]
  · intro t _ ht
    simp [channel_ordinary W hR x _ hγ hz,ht]

namespace Controls

variable (H : Controls D W u L R)
include H

lemma core_bound (hx : ∀ w, Small p (x w)) (hz : ζ ∈ (schedule u s).support j)
    (i : Stage s) (γ : Y) :
    coreEnergy D R j x i γ ζ ≤
      (1+x (i,i))^p * (gram p D.P γ γ + gram p D.U γ γ) + shift p L u R := by
  simp only [coreEnergy,gram,Selector.primary,Selector.reserve,stage_supported _ _ _ _ _ _ _ _ hz,
    adjust_Q H.p_pos (chartSize_pos u j),row_nil]
  have ht := corrected_pair H.hp H.R_one H.loss_le H.radius (H.P γ) (H.P γ) hx hz i
  have hu : corrected R j x ζ (row D.U γ) 0 i = dilate (1+x (i,i)) (row D.U γ) := by
    rw [corrected,tail_zero,add_zero]
  rw [hu,Q_dilate_pos p (hx (i,i)).pos,mul_add,add_right_comm]
  exact add_le_add_left ht _

lemma core_sum (hx : ∀ w, Small p (x w)) (hz : ζ ∈ (schedule u s).support j)
    (i : Stage s) (G : Finset Y) :
    ∑ γ ∈ G, coreEnergy D R j x i γ ζ ≤
      (1+x (i,i))^p * ∑ γ ∈ G, (gram p D.P γ γ + gram p D.U γ γ) + value D/2 := by
  refine (sum_le_sum fun γ _ ↦ H.core_bound hx hz i γ).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  exact add_le_add_right (H.shift_sum G) _

lemma core_regular (hx : ∀ w, Small p (x w)) (hz : ζ ∈ (schedule u s).support j)
    (i : Stage s) {γ : Y} (hγ : γ ∈ D.good) :
    coreEnergy D R j x i γ ζ ≤ 2 * value D := by
  have he := H.core_sum hx hz i {γ}
  simp only [sum_singleton,gram,D.regular_row _ hγ,D.zero_regular _ hγ,map_zero,add_zero] at he
  have ht := mul_le_mul_of_nonneg_right (hx (i,i)).2.2 (value_pos D).le
  unfold value at *
  linarith [D.toSeed.energy_pos]

lemma core_irregular (hx : ∀ w, Small p (x w)) (hz : ζ ∈ (schedule u s).support j)
    (i : Stage s) :
    ∑ γ ∈ irregular D.good, coreEnergy D R j x i γ ζ ≤ -value D := by
  refine (H.core_sum hx hz i _).trans ?_
  have h := hx (i,i)
  have he := value_pos D
  have ht := mul_le_mul_of_nonneg_left D.reserve.le
    (Real.rpow_pos_of_pos h.pos p).le
  unfold value at *
  linarith [mul_le_mul_of_nonneg_right h.2.1 he.le]

lemma core_mean (hx : ∀ w, Small p (x w)) (hz : ζ ∈ (schedule u s).support j)
    (i : Stage s) : coreEnergy D R j x i 0 ζ ≤ -value D := by
  have hm := H.core_sum hx hz i {0}
  rw [sum_singleton,sum_singleton] at hm
  have h := hx (i,i)
  have he := value_pos D
  have ht := mul_le_mul_of_nonneg_left D.mean.le (Real.rpow_pos_of_pos h.pos p).le
  unfold value at *
  linarith [mul_le_mul_of_nonneg_right h.2.1 he.le]

end Controls
end Equilateral.Higher.Selector

end

/-!
## Energy budgets across all channels

On nonordinary selectors at least one auxiliary channel pays the whole
regular budget. The reciprocal size sum bounds all their odd contributions
on the irregular core. At selector zero every auxiliary contributes its
full negative energy to the histogram.
-/

noncomputable section
open Finset
open scoped Classical
namespace Equilateral.Higher.Selector.Controls

variable {Y : Type} [AddCommGroup Y] [Module (ZMod 2) Y] [Fintype Y]
  {s u : ℕ} {p R L : ℝ} {j : ChartIdx s} {D : Core p Y} {W : Charge D} {x : Tuning s}
  {ζ : Words u s} (H : Controls D W u L R)

include H

lemma channel_irregular (hx : ∀ w, Small p (x w)) (hz : ζ ∈ (schedule u s).support j)
    (i : Stage s) :
    ∑ γ ∈ irregular D.good, energy p (channels W u R j x i) γ ζ ≤ 0 := by
  simp only [channel_energy,sum_add_distrib]
  rw [sum_comm (s := irregular D.good) (t := univ)]
  refine (add_le_add (H.core_irregular hx hz i)
    (sum_le_sum fun k _ ↦ aux_irregular_sum D W H.p_pos k hz)).trans ?_
  rw [← mul_sum]
  have ht := (mul_le_mul_of_nonneg_left (upper_sum u j)
    (mul_nonneg (by norm_num) (payment_pos D).le)).trans H.width
  linarith only [ht]

lemma channel_failed (hx : ∀ w, Small p (x w)) (hz : ζ ∈ (schedule u s).support j)
    (hf : ¬ (schedule u s).ordinary j ζ) (i : Stage s) :
    ∑ γ ∈ D.good, energy p (channels W u R j x i) γ ζ ≤ 0 := by
  have h : ¬ ∀ k, upper j k → ζ k ≠ 0 :=
    fun h ↦ hf (ordinary_iff.mpr ⟨hz,h⟩)
  push Not at h
  obtain ⟨k,hk,hk0⟩ := h
  let t : Upper j := ⟨k,hk⟩
  simp only [channel_energy,sum_add_distrib]
  rw [sum_comm (s := D.good) (t := univ)]
  simp only [aux_regular_sum D W H.p_pos _ hz]
  have hcore : ∑ γ ∈ D.good, coreEnergy D R j x i γ ζ ≤ payment D := by
    refine (sum_le_sum (fun γ hγ ↦ H.core_regular hx hz i hγ)).trans_eq ?_
    rw [sum_const,nsmul_eq_mul,payment,value]; ring
  let f (l : Upper j) := if ζ l.val = 0 then -payment D else 0
  have haux : ∑ l, f l ≤ -payment D := by
    rw [← add_sum_erase _ f (mem_univ t),show f t = -payment D from ite_eq_left hk0]
    refine add_le_of_nonpos_right (sum_nonpos fun l _ ↦ ?_)
    unfold f
    split; exact neg_nonpos.mpr (payment_pos D).le; exact le_rfl
  exact (add_le_add hcore haux).trans_eq (add_neg_cancel _)

lemma channel_mean (hx : ∀ w, Small p (x w)) (hz : ζ ∈ (schedule u s).support j)
    (i : Stage s) : energy p (channels W u R j x i) 0 ζ ≤ 0 := by
  rw [channel_energy]
  refine add_nonpos ((H.core_mean hx hz i).trans (neg_nonpos.mpr (value_pos D).le))
    (sum_nonpos fun k _ ↦ ?_)
  rw [aux_mean D W H.p_pos _ hz]
  split; exact neg_nonpos.mpr (payment_pos D).le; exact le_rfl

lemma channel_zero (hx : ∀ w, Small p (x w)) (j : ChartIdx s) (i : Stage s) :
    energy p (channels W u R j x i) 0 0 ≤
      -(value D + (Fintype.card (Upper j) : ℝ) * payment D) := by
  have hz := ((schedule u s).support j).zero_mem
  rw [channel_energy]
  simp only [aux_mean D W H.p_pos _ hz,Pi.zero_apply,ite_true,sum_const,card_univ,
    nsmul_eq_mul,mul_neg,neg_add]
  exact add_le_add_left (H.core_mean hx hz i) _

lemma stage_mixed {P V : Label Y → ℝ} (hP : Major L L (row P 0)) (hV : Major L L (row V 0))
    (hx : ∀ w, Small p (x w)) (j : ChartIdx s) (i l : Stage s)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    |Q p (dilate a (row (stageTable u p R j x P V i) 0))
      (dilate b (row (stageTable u p R j x P V l) 0))| ≤
        stageConstant p L * a * b^(p-1) := by
  have hz := ((schedule u s).support j).zero_mem
  change |Q p (dilate a (row _ (0,0))) (dilate b (row _ (0,0)))| ≤ _
  simp only [stage_supported _ _ _ _ _ _ _ _ hz,adjust_dilate,adjust_Q H.p_pos (chartSize_pos u j)]
  exact corrected_mixed H.hp H.R_one H.loss_le H.radius hP hV hx hz i l ha hab

lemma channel_mixed (hx : ∀ w, Small p (x w)) (j : ChartIdx s) (i l : Stage s)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    |mixed p (fun t ↦ row (channels W u R j x i t) 0)
      (fun t ↦ row (channels W u R j x l t) 0) a b| ≤
      (2 * stageConstant p L + Fintype.card (Upper j) * W.constant) * a * b^(p-1) := by
  have hzero : Major L L (row (fun _ : Label Y ↦ 0) 0) := by
    rw [row_nil]; exact (Major.zero L).mono H.radius.le
  rw [mixed,Fintype.sum_sum_type,Fintype.sum_bool]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add
    (H.stage_mixed (H.P 0) (H.P 0) hx j i l ha hab)
    (H.stage_mixed (H.U 0) hzero hx j i l ha hab)))
    ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ ↦ aux_mixed D W H.hp k ha hab u))).trans_eq ?_)
  rw [sum_const,card_univ,nsmul_eq_mul]; ring

end Equilateral.Higher.Selector.Controls
