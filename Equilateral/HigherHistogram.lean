import Equilateral.HigherScales
import Equilateral.HigherProfile

/-!
# Negative energy of the anchored histogram

Each mixed term is charged to the earlier stage. The sum of all later
charges is a geometric tail and is absorbed by that stage's own negative
energy. Zero coefficients are allowed.
-/

noncomputable section
open Finset
namespace Equilateral.Higher

variable {n : ℕ} {p R B C : ℝ}

private lemma absorb (hR : 2 ≤ R) (hC : 0 ≤ C) (hm : 4*C*R⁻¹ ≤ B)
    (T : Fin n → Fin n → ℝ) (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : ∀ i l, T i l = T l i)
    (hd : ∀ i, T i i ≤ -B*w i)
    (ho : ∀ i l, i < l → T i l ≤ C*w i*R⁻¹^(l.val-i.val)) :
    ∑ i, ∑ l, T i l ≤ 0 := by
  let U (i l : Fin n) := (if i = l then T i i else 0) + (if i < l then 2*T i l else 0)
  have he (i l : Fin n) : T i l + T l i = U i l + U l i := by
    unfold U
    rcases lt_trichotomy i l with h|rfl|h
    · simp [h,h.not_gt,h.ne,h.ne',hs i l,two_mul]
    · simp
    · simp [h,h.not_gt,h.ne,h.ne',hs i l,two_mul]
  have hr : 0 < R := by linarith
  have hr' : R⁻¹ ≤ 1/2 := by rw [one_div]; exact inv_anti₀ (by norm_num) hR
  have hrow (i : Fin n) : ∑ l, U i l ≤ 0 := by
    simp only [U,sum_add_distrib,sum_ite_eq,mem_univ,ite_true,← sum_filter,← mul_sum]
    let S := univ.filter (i < ·)
    have hinj : Set.InjOn (fun l : Fin n ↦ l.val - i.val) S := by
      intro l hl k hk he
      have hl' := (mem_filter.mp hl).2
      have hk' := (mem_filter.mp hk).2
      dsimp only at he
      omega
    have hl := lag_sum (inv_pos.mpr hr).le hr' (fun l : Fin n ↦ l.val - i.val)
      hinj (fun l h ↦ Nat.sub_pos_of_lt (mem_filter.mp h).2)
    have hu : (∑ l ∈ S, T i l) ≤ C*w i*(2*R⁻¹) := by
      refine (sum_le_sum (fun l h ↦ ho i l (mem_filter.mp h).2)).trans ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hl (mul_nonneg hC (hw i))
    change T i i + 2 * (∑ l ∈ S, T i l) ≤ 0
    linarith [hd i,mul_le_mul_of_nonneg_right hm (hw i)]
  have hsum (V : Fin n → Fin n → ℝ) :
      (∑ i, ∑ l, (V i l + V l i)) = 2 * ∑ i, ∑ l, V i l := by
    simp only [sum_add_distrib,two_mul]
    rw [sum_comm (f := fun i l ↦ V l i)]
  have h := hsum T
  simp only [he,hsum] at h
  linarith [show ∑ i, ∑ l, U i l ≤ 0 from sum_nonpos fun i _ ↦ hrow i]

variable {T : Type} [Fintype T]

/-- Mixed pairing between two complete scalar rows at prescribed radii. -/
def mixed (p : ℝ) (v w : T → Atom) (a b : ℝ) : ℝ :=
  ∑ t, Q p (dilate a (v t)) (dilate b (w t))

lemma mixed_comm (p : ℝ) (v w : T → Atom) (a b : ℝ) :
    mixed p v w a b = mixed p w v b a :=
  sum_congr rfl fun _ _ ↦ Q_comm _ _ _

lemma mixed_self (p : ℝ) (v : T → Atom) {a : ℝ} (ha : 0 < a) :
    mixed p v v a a = a^p * ∑ t, Q p (v t) (v t) := by
  simp only [mixed,Q_dilate_pos p ha,← mul_sum]

theorem histogram_nonpos (hR : 2 ≤ R) (hC : 0 ≤ C) (hm : 4*C*R⁻¹ ≤ B)
    (v : Fin n → T → Atom)
    (hd : ∀ i, (∑ t, Q p (v i t) (v i t)) ≤ -B)
    (ho : ∀ i l a b, 0 < a → a ≤ b →
      |mixed p (v i) (v l) a b| ≤ C*a*b^(p-1))
    (x : Fin n → ℝ) (hx : ∀ i, x i = 0 ∨ |x i| = ((R^p)^i.val)⁻¹) :
    (∑ t, let m := ∑ i, x i • dilate (R ^ i.val) (v i t); Q p m m) ≤ 0 := by
  have hr : 0 < R := by linarith
  have hρ : 0 < R ^ p := by positivity
  let G (i l : Fin n) := x i * x l * mixed p (v i) (v l) (R^i.val) (R^l.val)
  have hs (i l : Fin n) : G i l = G l i := by
    unfold G
    rw [mixed_comm,mul_comm (x i)]
  have hd' (i : Fin n) : G i i ≤ -B*|x i| := by
    have he : x i * x i * (R^p)^i.val = |x i| := by
      rcases hx i with h|h
      · simp [h]
      · rw [← sq,← sq_abs,h]
        field_simp
    unfold G
    rw [mixed_self p _ (by positivity),pow_rpow hr,← mul_assoc,he,mul_comm]
    exact mul_le_mul_of_nonneg_right (hd i) (abs_nonneg _)
  have ho' (i l : Fin n) (hil : i < l) :
      G i l ≤ C*|x i| * R⁻¹^(l.val-i.val) := by
    have ha : 0 < R ^ i.val := by positivity
    have hb : 0 < R ^ l.val := by positivity
    have hl : |x l| ≤ ((R^p)^l.val)⁻¹ := by
      rcases hx l with h|h
      · rw [h,abs_zero]; positivity
      · exact h.le
    have hh := ho i l _ _ ha (pow_le_pow_right₀ (by linarith) hil.le)
    refine (le_abs_self _).trans ?_
    unfold G
    rw [abs_mul,abs_mul]
    calc
      _ ≤ |x i| * ((R^p)^l.val)⁻¹ * (C*R^i.val*(R^l.val)^(p-1)) := by gcongr
      _ = _ := by
        have he : R^l.val = R^i.val * R^(l.val-i.val) := by
          rw [← pow_add,Nat.add_sub_of_le (show i.val ≤ l.val from hil.le)]
        rw [Real.rpow_sub hb,Real.rpow_one,pow_rpow hr,he,inv_pow]
        field_simp
  refine le_trans (b := ∑ i, ∑ l, G i l) ?_ (absorb hR hC hm G (fun i ↦ |x i|)
    (fun _ ↦ abs_nonneg _) hs hd' ho')
  apply le_of_eq
  simp only [Q_sum_left,Q_smul_left]
  simp only [map_sum,map_smul,smul_eq_mul,G,mixed,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_comm]
  exact sum_congr rfl fun l _ ↦ sum_congr rfl fun t _ ↦ by ring

end Equilateral.Higher
