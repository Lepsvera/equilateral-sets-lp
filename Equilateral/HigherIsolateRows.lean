import Equilateral.HigherPhase

/-!
# Regular and failed rows after alignment

Alignment translates the marker and the second coordinates of every test.
On a regular pair the translations multiply the whole stage sum by one
common sign, so marker orthogonality applies. On a failed pair a surviving
coefficient determines the stage and separates the marker.
-/

noncomputable section
open scoped Classical
open Finset
namespace Equilateral.Higher.Isolation
local notation "𝔽" => ZMod 2

variable {s n : ℕ} {Y Z B L : Type} [Field Y] [Algebra 𝔽 Y] [AddCommGroup Z] [Module 𝔽 Z]
  [Field B] [Algebra 𝔽 B] [Field L] [Algebra 𝔽 L]

namespace Room

variable (A : Room s Y Z B L)

/-- Marker translation in the physical macro coordinates. -/
def align (n : ℕ) (g : MarkerFreq s) : Macro s n Y L ≃ᵃ[𝔽] Macro s n Y L :=
  AffineEquiv.vaddConst 𝔽 (g,0,fun _ ↦ (0,A.stamp g))

theorem aligned {g g' : MarkerFreq s} {x x' : Macro s n Y L}
    (h : A.align n g x = A.align n g' x') :
    x.1 + g = x'.1 + g' ∧ x.2.1 = x'.2.1 ∧
    (∀ k, (x.2.2 k).1 = (x'.2.2 k).1) ∧
    (∀ k, (x.2.2 k).2 + A.stamp g = (x'.2.2 k).2 + A.stamp g') := by
  change x + (g,0,fun _ ↦ (0,A.stamp g)) = x' + (g',0,fun _ ↦ (0,A.stamp g')) at h
  refine ⟨congrArg Prod.fst h, ?_, ?_, ?_⟩
  · simpa using congrArg (fun z ↦ z.2.1) h
  · intro k
    simpa using congrArg (fun z ↦ (z.2.2 k).1) h
  · exact fun k ↦ congrArg (fun z ↦ (z.2.2 k).2) h

variable [Fintype Y] [Fintype L] (D : Schedule s Z) (good : Finset Y)
  (j : ChartIdx s) (c : Yˣ) {x x' : Macro s n Y L} {μ μ' : Y × Z} {g g' : MarkerFreq s}

def energy (s n : ℕ) (Y L : Type) [Fintype Y] [Fintype L] : ℝ :=
  (Fintype.card (Marker s) : ℝ) *
    (((Fintype.card (Macro s n Y L) : ℝ)⁻¹)^2 * period Y n ^ (2^s) * testNorm s Y L)

omit [Algebra 𝔽 Y] [Algebra 𝔽 L] in
theorem energy_pos (s n : ℕ) : 0 < energy s n Y L := by
  unfold energy period testNorm
  positivity

/-- The factor in the regular Gram matrix is the reciprocal of the
number of macro frequencies, as in Lemma 13.1. -/
theorem energy_eq_inv (s n : ℕ) (Y L : Type) [Fintype Y] [Fintype L] :
    energy s n Y L = (Fintype.card (Macro s n Y L) : ℝ)⁻¹ := by
  have hc : (Fintype.card (Macro s n Y L) : ℝ) =
      (Fintype.card (Marker s) : ℝ) * (period Y n ^ (2^s) * testNorm s Y L) := by
    simp only [Macro, Digits, Tests, Grid, Digit, Stage, Fintype.card_prod,
      Fintype.card_fun, Fintype.card_fin, ZMod.card, markerFreq_card, period,
      testNorm, Nat.cast_mul, Nat.cast_pow, sq, ← pow_mul, Nat.mul_comm (2^s) n]
  unfold energy
  calc
    _ = ((Fintype.card (Macro s n Y L) : ℝ)⁻¹)^2 *
        (Fintype.card (Macro s n Y L) : ℝ) := by rw [hc]; ring
    _ = _ := by
      by_cases hz : (Fintype.card (Macro s n Y L) : ℝ) = 0
      · rw [hz, inv_zero, mul_zero]
      · rw [sq, inv_mul_cancel_right₀ hz]

private theorem marker_sum (η η' : MarkerFreq s) :
    (∑ i : Stage s, chi (stage s i) η * chi (stage s i) η') =
      if η = η' then (Fintype.card (Marker s) : ℝ) else 0 := by
  refine (Equiv.sum_comp (stage s) (fun u ↦ chi u η * chi u η')).trans ?_
  exact chi_orthogonal η η'

theorem regular (hg : 0 ∉ good) (h : (localWord c μ).1 ∈ good)
    (ho : D.ordinary j μ.2) (ha : A.align n g x = A.align n g' x') :
    (∑ i, A.weight D good j c x μ i * A.weight D good j c x' μ i * period Y n ^ i.val) =
      if g = g' then energy s n Y L else 0 := by
  let b := ((Fintype.card (Macro s n Y L) : ℝ)⁻¹)^2 * period Y n ^ (2^s)
  let e := A.tests D good j c x.2.2 μ 0 * A.tests D good j c x'.2.2 μ 0
  obtain ⟨hm,hd,ht,-⟩ := A.aligned ha
  have hβ := core_ne_zero good hg h
  have he (i : Stage s) :
      A.weight D good j c x μ i * A.weight D good j c x' μ i * period Y n ^ i.val =
      (chi (stage s i) x.1 * chi (stage s i) x'.1) * (b * e) := by
    unfold weight b e
    rw [← hd, ← A.tests_regular_pair D good j c i 0 hg h ho ht,
      ← digits_scale hβ x.2.1 i]
    ring
  simp_rw [he]
  rw [← sum_mul, marker_sum]
  by_cases hgg : g = g'
  · subst g'
    have hx := (A.align n g).injective ha
    subst x'
    have he' : e = testNorm s Y L := by
      rw [show e = A.tests D good j c x.2.2 μ 0 ^ 2 from (sq _).symm]
      exact A.tests_regular_sq D good j c _ _ hg h ho
    rw [ite_eq_left rfl, ite_eq_left rfl, he']
    rfl
  · have hxx : x.1 ≠ x'.1 := fun h ↦ hgg (add_left_cancel (by rw [h] at hm; exact hm))
    rw [ite_eq_right hxx, ite_eq_right hgg, zero_mul]

theorem survives {i : Stage s} {k : Test s Y} (hf : testWord D good j c μ k = 0)
    (h : A.weight D good j c x μ i ≠ 0) :
    (x.2.2 k).1 = A.ins μ ∧ (x.2.2 k).2 = A.key i μ := by
  apply A.recover D good j c (i := i) hf
  intro hz
  simp [weight, hz] at h

theorem isolate (regularClass : Prop) (hμ : μ ≠ 0) (hs : μ.2 ∈ D.support j)
    (hf : ¬ regularClass ∨ ¬ D.ordinary j μ.2) (x : Macro s n Y L) :
    ∃ (i : Stage s) (a : ℝ), 0 ≤ a ∧ ∀ c : Yˣ,
      ((localWord c μ).1 ∈ good ↔ regularClass) →
      A.weight D good j c x μ i ^ 2 = a ∧
        ∀ l, l ≠ i → A.weight D good j c x μ l = 0 := by
  obtain ⟨k,hk⟩ := fails_exists D j hs hf
  by_cases h : ∃ (i : Stage s) (c : Yˣ),
      ((localWord c μ).1 ∈ good ↔ regularClass) ∧ A.weight D good j c x μ i ≠ 0
  · obtain ⟨i,c,hc,hi⟩ := h
    refine ⟨i, A.weight D good j c x μ i ^ 2, sq_nonneg _, ?_⟩
    intro c' hc'
    constructor
    · simp only [weight, mul_pow, A.tests_sq_congr D good j c' x.2.2 i (hc'.trans hc.symm)]
    · intro l hl
      by_contra hn
      have h₁ := A.survives D good j c ((testWord_zero_iff D good j hc k).mpr hk) hi
      have h₂ := A.survives D good j c' ((testWord_zero_iff D good j hc' k).mpr hk) hn
      exact hl (A.key_injective hμ (h₂.2.symm.trans h₁.2))
  · push Not at h
    exact ⟨0,0,le_rfl, fun c hc ↦ ⟨by rw [h 0 c hc, zero_pow (by decide)],
      fun l _ ↦ h l c hc⟩⟩

/-- Lemma 13.2(ii). A common failed test recovers both the marker
and the entire local word, without requiring agreement of the core words. -/
theorem separate_of_failure {k : Test s Y} (ha : A.align n g x = A.align n g' x')
    (hk : testWord D good j c μ k = 0) (hk' : testWord D good j c μ' k = 0)
    (h : ∃ i, A.weight D good j c x μ i ≠ 0)
    (h' : ∃ i, A.weight D good j c x' μ' i ≠ 0) : g = g' ∧ μ = μ' := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨i',hi'⟩ := h'
  obtain ⟨h₁,h₂⟩ := A.survives D good j c hk hi
  obtain ⟨h₁',h₂'⟩ := A.survives D good j c hk' hi'
  obtain ⟨-,-,hp,hq⟩ := A.aligned ha
  exact ⟨A.recover_marker (i := i) (i' := i') (μ := μ) (μ' := μ')
    (by rw [← h₂, ← h₂']; exact hq k), A.ins_injective (h₁.symm.trans ((hp k).trans h₁'))⟩

/-- The projection argument supplies the common failure via the core or an upper slot. -/
theorem separate (hβ : μ.1 = μ'.1) (ha : A.align n g x = A.align n g' x')
    (hf : (localWord c μ).1 ∉ good ∨
      ∃ k, upper j k ∧ D.test k μ.2 = 0 ∧ D.test k μ'.2 = 0)
    (h : ∃ i, A.weight D good j c x μ i ≠ 0)
    (h' : ∃ i, A.weight D good j c x' μ' i ≠ 0) : g = g' ∧ μ = μ' := by
  obtain ⟨k,hk,hk'⟩ := common_failure D good j hβ hf
  exact A.separate_of_failure D good j c ha hk hk' h h'

theorem histogram (x : Macro s n Y L) :
    ∃ (a : ℝ) (y : Stage s → ℝ),
      (∀ i, y i = 0 ∨ |y i| = (period Y n ^ i.val)⁻¹) ∧
      ∀ i, A.weight D good j c x 0 i = a * y i := by
  have hp : 0 < period Y n := by unfold period; positivity
  let r := period Y n ^ (2^s)
  have hr : 0 < r := by unfold r; positivity
  refine ⟨(Fintype.card (Macro s n Y L) : ℝ)⁻¹ * (r * A.tests D good j c x.2.2 0 0),
    fun i ↦ chi (stage s i) x.1 * digits 0 x.2.1 i / r, ?_, ?_⟩
  · intro i
    rcases digits_histogram x.2.1 i with h | h
    · left; simp [h]
    right
    have hχ : |chi (stage s i) x.1| = 1 := by
      rcases chi_sign (stage s i) x.1 with h|h <;> simp [h]
    rw [abs_div, abs_mul, hχ, one_mul, h, abs_of_pos hr]
    apply (div_eq_iff hr.ne').mpr
    have he : period Y n ^ (2^s-i.val) * period Y n ^ i.val = r := by
      rw [← pow_add, Nat.sub_add_cancel i.isLt.le]
    rw [← he]
    field_simp
  · intro i
    rw [weight, tests_zero]
    change _ * (_ * (digits 0 x.2.1 i * _)) = _
    field_simp

end Room
end Equilateral.Higher.Isolation
