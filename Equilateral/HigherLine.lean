import Equilateral.HigherTransform

/-!
# Freeing one upper word

All active coordinates except one are pinned to zero. The remaining
coordinate may carry an arbitrary factor. We will use the constant factor
on the even dipoles and a quadratic sign on the odd ones.
-/

noncomputable section
open Finset
open scoped Classical
namespace Equilateral.Higher.Selector

variable {s u : ℕ} {j : ChartIdx s}

def onLine (k : Upper j) (z : Keys u s) : Prop :=
  ∀ l, ¬ dropped j l → l ≠ k.val → z l = 0

def lineFactor (k : Upper j) (d : Factors u s) : Factors u s :=
  fun l z ↦ if l = k.val then d l z else if z = 0 then 1 else 0

lemma product_line (k : Upper j) (d : Factors u s) (z : Keys u s) :
    product j (lineFactor k d) z = if onLine k z then d k.val (z k.val) else 0 := by
  by_cases h : onLine k z
  · rw [ite_eq_left h,product,prod_eq_single_of_mem k.val (mem_univ _)]
    · simp [lineFactor,upper_not_dropped k.property]
    · intro l _ hl
      by_cases hd : dropped j l
      · simp [hd]
      · simp [lineFactor,hd,hl,h l hd hl]
  · rw [ite_eq_right h]
    unfold onLine at h
    push Not at h
    obtain ⟨l,hd,hl,hz⟩ := h
    exact prod_eq_zero (mem_univ l) (by simp [lineFactor,hd,hl,hz])

lemma fourier_line (k : Upper j) (d : Factors u s) (ζ : Words u s) :
    fourier j (lineFactor k d) ζ =
      if ζ ∈ (schedule u s).support j then ∑ w, chi (ζ k.val) w * d k.val w else 0 := by
  by_cases hz : ζ ∈ (schedule u s).support j
  · rw [ite_eq_left hz,fourier,prod_eq_single_of_mem k.val (mem_univ _)]
    · simp [lineFactor,upper_not_dropped k.property]
    · intro l _ hl
      by_cases hd : dropped j l
      · rw [ite_eq_left hd,ite_eq_left (mem_support.mp hz l hd)]
      · simp only [lineFactor,ite_eq_right hd,ite_eq_right hl,guard_sum]
  · rw [ite_eq_right hz,fourier_unsupported _ hz]

lemma line_sum (k : Upper j) (d : Factors u s) (ζ : Words u s) :
    (∑ z, chi ζ (piLabel (Axis u) z) * (if onLine k z then d k.val (z k.val) else 0)) =
      denominator u j *
        (if ζ ∈ (schedule u s).support j then ∑ w, chi (ζ k.val) w * d k.val w else 0) := by
  simpa only [product_line,fourier_line] using fourier_sum j (lineFactor k d) ζ

def wave (u : ℕ) (k : Slot s) (ζ : Words u s) : ℝ :=
  ∑ w, chi (ζ k) w * bend w

lemma wave_sq (u : ℕ) (k : Slot s) (ζ : Words u s) :
    wave u k ζ ^ 2 = q u k := bend_sq _ _ _

lemma wave_even (k : Upper j) (ζ : Words u s) :
    (∑ z, chi ζ (piLabel (Axis u) z) * (if onLine k z then 1 else 0)) =
      denominator u j * (if ζ ∈ (schedule u s).support j then
        if ζ k.val = 0 then q u k.val else 0 else 0) := by
  simpa only [mul_one,full_sum] using line_sum k (fun _ _ ↦ 1) ζ

lemma wave_odd (k : Upper j) (ζ : Words u s) :
    (∑ z, chi ζ (piLabel (Axis u) z) * (if onLine k z then bend (z k.val) else 0)) =
      denominator u j *
        (if ζ ∈ (schedule u s).support j then wave u k.val ζ else 0) :=
  line_sum k (fun _ z ↦ bend z) ζ

end Equilateral.Higher.Selector
