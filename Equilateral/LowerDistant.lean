import Equilateral.LowerEstimates

/-!
# Moment cancellation at separated scales

Removing the off-origin mass and the signed moment leaves a quadratic
remainder. On a ball of radius a, a source at distance at least ρa has
an additional factor ρ^(p−2). The definition below propagates this gain
through sums of anchored atoms before the moments are cancelled.
-/

noncomputable section
open Finset
namespace Equilateral.Lower

/-- A uniform estimate for the remainder against atoms of radius at most `a`. -/
def Distant (p a : ℝ) (μ : Atom) (c : ℝ) : Prop :=
  ∀ r : ℝ, |r| ≤ a → |remainder p r μ| ≤ c * (a ^ (p/2) * |r| ^ (p/2))

namespace Distant

variable {p a c c' w : ℝ} {μ ν : Atom}

theorem nonneg (h : Distant p a μ c) (ha : 0 < a) : 0 ≤ c := by
  have h' := (abs_nonneg _).trans (h a (abs_of_pos ha).le)
  exact nonneg_of_mul_nonneg_left h' (by positivity)

theorem zero (p a : ℝ) : Distant p a 0 0 := by
  intro r _
  simp

theorem mono (h : Distant p a μ c) (hc : c ≤ c') : Distant p a μ c' := by
  intro r hr
  have ha := (abs_nonneg _).trans hr
  exact (h r hr).trans (mul_le_mul_of_nonneg_right hc (by positivity))

theorem add (h : Distant p a μ c) (h' : Distant p a ν c') : Distant p a (μ + ν) (c + c') := by
  intro r hr
  rw [map_add, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h r hr) (h' r hr))

theorem smul (h : Distant p a μ c) (t : ℝ) : Distant p a (t • μ) (|t| * c) := by
  intro r hr
  rw [map_smul, smul_eq_mul, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h r hr) (abs_nonneg _)

theorem sign (h : Distant p a μ c) {t : ℝ} (ht : |t| = 1) : Distant p a (t • μ) c := by
  simpa only [ht, one_mul] using h.smul t

theorem sub (h : Distant p a μ c) (h' : Distant p a ν c') : Distant p a (μ - ν) (c + c') := by
  rw [sub_eq_add_neg]
  exact h.add (by simpa using h'.sign (show |(-1:ℝ)| = 1 by norm_num))

theorem sum {ι : Type*} {s : Finset ι} {f : ι → Atom} {b : ι → ℝ}
    (h : ∀ i ∈ s, Distant p a (f i) (b i)) :
    Distant p a (∑ i ∈ s, f i) (∑ i ∈ s, b i) := by
  intro r hr
  rw [map_sum, Finset.sum_mul]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i hi => h i hi r hr)

theorem sum_const {ι : Type*} {s : Finset ι} {f : ι → Atom}
    (h : ∀ i ∈ s, Distant p a (f i) c) : Distant p a (∑ i ∈ s, f i) (s.card * c) := by
  simpa only [Finset.sum_const, nsmul_eq_mul] using sum (b := fun _ => c) h

/-- Recover the pairing estimate once the two moments vanish. -/
theorem Q_le (h : Distant p a μ c) (ha : 0 < a) (hn : Neutral p μ) (hw : Weight p a ν w) :
    |Q p μ ν| ≤ c * a ^ (p/2) * w := by
  apply hw (Q p μ) _ (mul_nonneg (h.nonneg ha) (by positivity))
  intro r hr
  rw [Q_comm, ← hn.remainder_eq, mul_assoc]
  exact h r hr

variable {K : Constants p} {ρ b x y : ℝ}

/-- Convert the quadratic Taylor bound into a half-power bound at scale `a`. -/
theorem atom (h : Estimates K) (ha : 0 < a) (hr : 2 ≤ ρ) (hy : y = 0 ∨ ρ * a ≤ |y|) :
    Distant p a (D y) (K.C * ρ ^ (p - 2)) := by
  have hρ : 0 < ρ := by linarith
  have hc : 0 < K.C := zero_lt_one.trans_le K.hC
  rcases hy with rfl | hy
  · rw [D_zero]
    exact (zero _ _).mono (by positivity)
  intro r hrad
  have hy' : 0 < |y| := (mul_pos hρ ha).trans_le hy
  have hfar : 2 * |r| ≤ |y| := (mul_le_mul hr hrad (abs_nonneg _) hρ.le).trans hy
  have h1 : |r| ^ 2 ≤ |r| ^ (p/2) * a ^ (2-p/2) := by
    calc
      _ = |r| ^ (p/2) * |r| ^ (2-p/2) := by
        rw [← Real.rpow_add_of_nonneg (abs_nonneg _) (by linarith [K.hp]) (by linarith [K.hq]),
          show p/2 + (2-p/2) = 2 by ring, Real.rpow_two]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (abs_nonneg _) hrad (by linarith [K.hq])) (by positivity)
  have h2 := Real.rpow_le_rpow_of_nonpos (mul_pos hρ ha) hy (sub_nonpos.mpr K.hq.le)
  refine (h.far r y hy' hfar).trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_left h1 hc.le) h2 (by positivity)
    (by positivity)).trans_eq ?_
  rw [Real.mul_rpow hρ.le ha.le]
  have he : a ^ (2-p/2) * a ^ (p-2) = a ^ (p/2) := by
    rw [← Real.rpow_add ha, show 2-p/2 + (p-2) = p/2 by ring]
  conv_rhs => rw [← he]
  ring

theorem contact (h : Estimates K) (ha : 0 < a) (hr : 2 ≤ ρ) (hb : 0 < b)
    (hs : ρ*a ≤ K.δ*b) (hx : x ∈ Set.Icc (-1:ℝ) 1) :
    Distant p a (Lower.contact K.δ b x) (4 * (K.C * ρ ^ (p-2))) := by
  have hy (u : ℝ) (hu : u ∈ Set.Icc (-1:ℝ) 1) : ρ*a ≤ |b * slide K.δ u| := by
    rw [mul_comm b]
    exact hs.trans ((mul_le_mul_of_nonneg_right (slide_mem K.δle hu).1 hb.le).trans
      (le_abs_self _))
  have hx' : -x ∈ Set.Icc (-1:ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have h₁ := (atom h ha hr (Or.inr (hy x hx))).sub (atom h ha hr (Or.inr (hy _ hx')))
  have h₂ := (atom h ha hr (Or.inr ((hy x hx).trans_eq (abs_neg _).symm))).sub
    (atom h ha hr (Or.inr ((hy _ hx').trans_eq (abs_neg _).symm)))
  exact (h₁.add h₂).mono (by linarith)

end Distant
end Equilateral.Lower
