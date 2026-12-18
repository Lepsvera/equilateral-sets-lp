import Equilateral.HigherMerge
import Equilateral.HigherSelectorCost
import Equilateral.HigherDipole

/-!
# Physical realization of the orthogonal stage rows

The principal product table occupies the empty mask. An earlier stage
uses its positive and negative masks, with a varying and a fixed scale.
The second core table uses only the empty mask.
-/

noncomputable section
open Finset
open scoped Classical
namespace Equilateral.Higher.Selector
open StageRows

variable {Y : Type} [AddCommGroup Y] [Module (ZMod 2) Y] [Fintype Y]
  {s u : ℕ} {p R : ℝ} {j : ChartIdx s} {i : Stage s}

abbrev Tuning (s : ℕ) := Params (2 ^ s)

def step (R : ℝ) (x : Tuning s) (r : Old j i) (b : Bool) :=
  R⁻¹ ^ gap r * (1 + if b then 0 else x (i,r.val))

def entry (R : ℝ) (x : Tuning s) (P V : Label Y → ℝ) (e : Piece j i) (v : Label Y) : ℝ :=
  match e with
  | none => (1 + x (i,i)) * P v
  | some (r,b) => step R x r b * V v

def stageTable (u : ℕ) (p R : ℝ) (j : ChartIdx s) (x : Tuning s)
    (P V : Label Y → ℝ) (i : Stage s) : Label (Y × Words u s) → ℝ :=
  encode p j (merge j (@cover s j i) (entry R x P V))

def tailTerm (R : ℝ) (x : Tuning s) (ζ : Words u s) (ν : Atom)
    (r : Old j i) (b : Bool) : Atom :=
  impact j (frame r b) ζ • dilate (step R x r b) ν

def tail (R : ℝ) (j : ChartIdx s) (x : Tuning s) (ζ : Words u s) (ν : Atom)
    (i : Stage s) : Atom :=
  ∑ r : Old j i, ∑ b, tailTerm R x ζ ν r b

lemma tail_zero (R : ℝ) (j : ChartIdx s) (x : Tuning s) (ζ : Words u s) (i : Stage s) :
    tail R j x ζ 0 i = 0 := by simp [tail,tailTerm]

def corrected (R : ℝ) (j : ChartIdx s) (x : Tuning s) (ζ : Words u s) (μ ν : Atom)
    (i : Stage s) : Atom :=
  dilate (1 + x (i,i)) μ + tail R j x ζ ν i

lemma stage_unsupported (p R : ℝ) (j : ChartIdx s) (x : Tuning s)
    (P V : Label Y → ℝ) (i : Stage s) (γ : Y) {ζ : Words u s}
    (hz : ζ ∉ (schedule u s).support j) :
    row (stageTable u p R j x P V i) (γ,ζ) = 0 := by
  rw [stageTable,row_encoded_merge _ _ _ (fun t _ ↦ cover_upper t) (cover_injective j i)]
  simp [impact,fourier_unsupported _ hz]

lemma stage_supported (p R : ℝ) (j : ChartIdx s) (x : Tuning s)
    (P V : Label Y → ℝ) (i : Stage s) (γ : Y) {ζ : Words u s}
    (hz : ζ ∈ (schedule u s).support j) :
    row (stageTable u p R j x P V i) (γ,ζ) =
      adjust p (chartSize u j) (corrected R j x ζ (row P γ) (row V γ) i) := by
  rw [stageTable,row_encoded_merge _ _ _ (fun t _ ↦ cover_upper t) (cover_injective j i)]
  congr 1
  rw [Fintype.sum_option,Fintype.sum_prod_type]
  unfold entry
  simp only [cover,impact_head hz,one_smul,row_scaled,corrected,tail,tailTerm]

lemma cancel_gap (hR : 0 < R) (r : Old j i) :
    R ^ i.val * (R⁻¹) ^ gap r = R ^ r.val.val := by
  have hr : r.val.val < i.val := (mem_prior.mp r.property).1
  rw [inv_pow, ← div_eq_mul_inv,div_eq_iff (by positivity),← pow_add,gap,
    Nat.add_sub_of_le hr.le]

lemma ordinary_term (hR : 0 < R) (x : Tuning s) {ζ : Words u s}
    (hz : (schedule u s).ordinary j ζ) (ν : Atom) (r : Old j i) :
    dilate (R ^ i.val) (∑ b, tailTerm R x ζ ν r b) =
      atScale ν R r.val.val (x (i,r.val)) - atScale ν R r.val.val 0 := by
  have h (b : Bool) : impact j (frame r b) ζ = sign b :=
    (impact_ordinary (fun _ hk ↦ frame_above hk) hz).trans (frame_sign r b)
  rw [Fintype.sum_bool]
  simp only [tailTerm,h,map_add,map_neg,dilate_dilate,step,← mul_assoc,cancel_gap hR,
    atScale,sign,Bool.false_eq_true,ite_true,ite_false,neg_smul,one_smul,sub_eq_neg_add]

lemma ordinary_primary (hR : 0 < R) (x : Tuning s) {ζ : Words u s}
    (hz : (schedule u s).ordinary j ζ) (μ : Atom) (i : Stage s) :
    dilate (R ^ i.val) (corrected R j x ζ μ μ i) = assembled μ R (modulus j) x i := by
  rw [corrected,map_add,dilate_dilate,assembled_eq,tail,map_sum]
  congr 1
  rw [sum_subtype (p := fun r ↦ r ∈ prior (modulus j) i) (prior (modulus j) i)
    (fun _ ↦ Iff.rfl)]
  exact sum_congr rfl fun r _ ↦ ordinary_term hR x hz μ r

end Equilateral.Higher.Selector

end

/-!
## Uniform control of the physical corrections

A mask's Fourier coefficient grows at most exponentially in the stage
distance. Choosing the scale ratio after the selector width makes every
tail small in weighted absolute mass, uniformly over all selector words.
-/

noncomputable section
open Finset
open scoped Classical
namespace Equilateral.Higher.Selector

variable {s u : ℕ} {p R L : ℝ} {j : ChartIdx s} {i : Stage s} {x : Tuning s}
  {μ ν : Atom} {ζ : Words u s}

def loss (u : ℕ) (R : ℝ) := base u * R⁻¹

lemma loss_pos (u : ℕ) (hR : 0 < R) : 0 < loss u R :=
  mul_pos (base_pos _) (inv_pos.mpr hR)

lemma head_major (hL : 0 < L) (hμ : Major L L μ) (hx : ∀ w, Small p (x w))
    (i : Stage s) : Major (2*L) (2*L) (dilate (1 + x (i,i)) μ) := by
  have h : |1 + x (i,i)| * L ≤ 2 * L := by
    apply mul_le_mul_of_nonneg_right _ hL.le
    rw [abs_of_pos (hx _).pos]
    linarith [(abs_le.mp (hx (i,i)).1).2]
  exact (hμ.scale h).mono h

lemma step_bound (hR : 1 ≤ R) (hx : ∀ w, Small p (x w)) (r : Old j i) (b : Bool) :
    |step R x r b| ≤ R⁻¹ ^ gap r * 2 := by
  have hr := zero_lt_one.trans_le hR
  have hb : Small p (if b then 0 else x (i,r.val)) := by
    split; exact Small.zero _; exact hx _
  rw [step,abs_mul,abs_of_pos (by positivity : 0 < R⁻¹ ^ gap r),abs_of_pos hb.pos]
  exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp hb.1).2]) (by positivity)

lemma term_major (hR : 1 ≤ R) (hL : 0 < L) (hν : Major L L ν)
    (hx : ∀ w, Small p (x w)) (hz : ζ ∈ (schedule u s).support j)
    (r : Old j i) (b : Bool) :
    Major (2*L) (2*L*loss u R ^ gap r) (tailTerm R x ζ ν r b) := by
  have hs := step_bound hR hx r b
  have hr := zero_lt_one.trans_le hR
  have ht : |step R x r b| * L ≤ 2*L := by
    apply mul_le_mul_of_nonneg_right _ hL.le
    exact hs.trans (mul_le_of_le_one_left (by norm_num)
      (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hR)))
  have hm : |impact j (frame r b) ζ| ≤ base u ^ gap r :=
    (impact_bound (fun _ hk ↦ frame_above hk) hz).trans (frame_bound u r b)
  have hbase := base_pos u
  refine ((hν.scale ht).smul _).mono ?_
  calc
    _ ≤ base u ^ gap r * (R⁻¹ ^ gap r * 2 * L) := by gcongr
    _ = _ := by rw [loss,mul_pow]; ring

lemma tail_major (hR : 1 ≤ R) (hl : loss u R ≤ 1/2) (hL : 0 < L)
    (hν : Major L L ν) (hx : ∀ w, Small p (x w))
    (hz : ζ ∈ (schedule u s).support j) (i : Stage s) :
    Major (2*L) (8*L*loss u R) (tail R j x ζ ν i) := by
  unfold tail
  refine (Major.sum (fun r _ ↦ Major.sum (fun b _ ↦ term_major hR hL hν hx hz r b))).mono ?_
  simp only [sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat,← mul_sum]
  have he : ∑ r : Old j i, loss u R ^ gap r ≤ 2 * loss u R :=
    lag_sum (loss_pos u (zero_lt_one.trans_le hR)).le hl gap
      (gap_injective j i).injOn (fun r _ ↦ gap_pos r)
  linarith [mul_le_mul_of_nonneg_left he hL.le]

lemma corrected_major (hR : 1 ≤ R) (hl : loss u R ≤ 1/2) (hL : 0 < L)
    (hμ : Major L L μ) (hν : Major L L ν) (hx : ∀ w, Small p (x w))
    (hz : ζ ∈ (schedule u s).support j) (i : Stage s) :
    Major (2*L) (6*L) (corrected R j x ζ μ ν i) := by
  refine ((head_major hL hμ hx i).add (tail_major hR hl hL hν hx hz i)).mono ?_
  nlinarith

def stageConstant (p L : ℝ) := dipoleConstant p (2*L) * (6*L) * (6*L)

lemma stageConstant_pos (hp : 0 < p) (hL : 0 < L) : 0 < stageConstant p L :=
  mul_pos (mul_pos (dipoleConstant_pos hp (by positivity)) (by positivity)) (by positivity)

def shift (p L : ℝ) (u : ℕ) (R : ℝ) :=
  dipoleConstant p (2*L) * (8*L*loss u R) * (8*L)

lemma corrected_pair (hp : 2 ≤ p) (hR : 1 ≤ R) (hl : loss u R ≤ 1/2) (hL : 0 < L)
    (hμ : Major L L μ) (hν : Major L L ν) (hx : ∀ w, Small p (x w))
    (hz : ζ ∈ (schedule u s).support j) (i : Stage s) :
    Q p (corrected R j x ζ μ ν i) (corrected R j x ζ μ ν i) ≤
      (1+x (i,i))^p * Q p μ μ + shift p L u R := by
  let m := dilate (1+x (i,i)) μ
  let t := tail R j x ζ ν i
  let M := corrected R j x ζ μ ν i
  have he : Q p M M = Q p m m + Q p t M + Q p t m := by
    change Q p (m+t) (m+t) = _ + Q p t (m+t) + _
    rw [map_add (Q p) m t,LinearMap.add_apply,map_add (Q p m),Q_comm p m t]
    ring
  have hL' : 0 < 2*L := by positivity
  have hr := loss_pos u (zero_lt_one.trans_le hR)
  have ht : Major (2*L) (8*L*loss u R) t := tail_major hR hl hL hν hx hz i
  have hM : Major (2*L) (6*L) M := corrected_major hR hl hL hμ hν hx hz i
  have hm : Major (2*L) (2*L) m := head_major hL hμ hx i
  have h₁ := (le_abs_self _).trans (ht.pair hp hL' (by positivity) hM)
  have h₂ := (le_abs_self _).trans (ht.pair hp hL' (by positivity) hm)
  change Q p M M ≤ _
  rw [he,show Q p m m = _ from Q_dilate_pos p (hx (i,i)).pos μ μ,shift]
  linarith

lemma corrected_mixed (hp : 2 ≤ p) (hR : 1 ≤ R) (hl : loss u R ≤ 1/2) (hL : 0 < L)
    (hμ : Major L L μ) (hν : Major L L ν) (hx : ∀ w, Small p (x w))
    (hz : ζ ∈ (schedule u s).support j) (i l : Stage s)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    |Q p (dilate a (corrected R j x ζ μ ν i)) (dilate b (corrected R j x ζ μ ν l))| ≤
      stageConstant p L * a * b^(p-1) :=
  (corrected_major hR hl hL hμ hν hx hz i).mixed hp (by positivity) (by positivity)
    (corrected_major hR hl hL hμ hν hx hz l) ha hab

end Equilateral.Higher.Selector
