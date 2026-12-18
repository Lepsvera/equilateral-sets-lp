import Equilateral.HigherProfile
import Equilateral.WalshEnergy
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Scalar core and its negative reserves

The regular energy is measured in normalized Walsh units. Parseval and the
nonnegativity of the original histogram give two estimates at once. A
single character table moves some energy from the histogram to a chosen
irregular frequency, making both reserves strictly negative.
-/

noncomputable section
open Finset
open scoped Classical
namespace Equilateral.Higher
local notation "𝔽" => ZMod 2

variable {Y X : Type} [AddCommGroup Y] [Module 𝔽 Y] [Fintype Y]
  [AddCommGroup X] [Module 𝔽 X] [Fintype X] {p : ℝ}

/-- Data supplied by the product of marked planes. -/
structure Seed (p : ℝ) (Y : Type) [AddCommGroup Y] [Module 𝔽 Y] [Fintype Y] where
  P : Label Y → ℝ
  positive : ∀ u, 0 < P u
  cost : ∑ u, |P u| ^ p ≤ 11 / 10
  good : Finset Y
  size : 2048 ≤ (Fintype.card Y : ℝ)
  density : 15/16 * (Fintype.card Y : ℝ) ≤ good.card
  zero_not_mem : 0 ∉ good
  τ : Atom
  regular_row : ∀ f ∈ good, row P f = τ
  head : 6 < (Fintype.card Y : ℝ)^2 * Q p τ τ
  A : Y
  B : Y
  irrA : A ∈ irregular good
  irrB : B ∈ irregular good
  regAB : A + B ∈ good
  smooth : ContDiff ℝ 1 (fun t ↦ Q p τ (dilate t τ))
  decay : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 4 →
    |Q p τ (dilate t τ)| ≤ C * t ^ (⌊p⌋₊+1)

/-- Adding a character leaves the regular rows fixed. -/
structure Core (p : ℝ) (Y : Type) [AddCommGroup Y] [Module 𝔽 Y] [Fintype Y]
    extends Seed p Y where
  U : Label Y → ℝ
  zero_regular : ∀ γ ∈ good, row U γ = 0
  reserve : ∑ γ ∈ irregular good, (gram p P γ γ + gram p U γ γ) < -20 * Q p τ τ
  mean : gram p P 0 0 + gram p U 0 0 < -8 * Q p τ τ

omit [Module 𝔽 Y] in
@[simp] lemma mem_irregular {good : Finset Y} {γ : Y} :
    γ ∈ irregular good ↔ γ ≠ 0 ∧ γ ∉ good := by simp [irregular]

namespace Seed

/-- The profile and its estimates do not depend on the coordinates chosen
for the binary space. We will use this to identify it with a finite field. -/
def reindex (D : Seed p X) (e : X ≃ₗ[𝔽] Y) : Seed p Y where
  P u := D.P (u.comp e.toLinearMap)
  positive _ := D.positive _
  cost := by
    let h : Label Y ≃ Label X := e.dualMap.toEquiv
    exact (h.sum_comp (fun u ↦ |D.P u| ^ p)).trans_le D.cost
  good := D.good.image e
  size := by rw [← Fintype.card_congr e.toEquiv]; exact D.size
  density := by
    rw [card_image_of_injective _ e.injective, ← Fintype.card_congr e.toEquiv]
    exact D.density
  zero_not_mem := by
    intro h
    obtain ⟨x,hx,hxe⟩ := mem_image.mp h
    exact D.zero_not_mem ((e.map_eq_zero_iff.mp hxe) ▸ hx)
  τ := D.τ
  regular_row := by
    intro f hf
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hf
    exact (row_pullback_at D.P (J := e.toLinearMap) e.injective x).trans (D.regular_row x hx)
  head := by rw [← Fintype.card_congr e.toEquiv]; exact D.head
  A := e D.A
  B := e D.B
  irrA := by simpa [mem_irregular, e.injective.mem_finset_image] using D.irrA
  irrB := by simpa [mem_irregular, e.injective.mem_finset_image] using D.irrB
  regAB := by rw [← map_add]; exact mem_image_of_mem e D.regAB
  smooth := D.smooth
  decay := D.decay

variable (D : Seed p Y)

lemma energy_pos : 0 < Q p D.τ D.τ := by
  have h := D.head
  exact pos_of_mul_pos_right (lt_trans (by norm_num : (0:ℝ)<6) h) (sq_nonneg _)

lemma good_nonempty : D.good.Nonempty := by
  have h : 0 < (D.good.card : ℝ) := by linarith [D.size,D.density]
  exact card_pos.mp (by exact_mod_cast h)

lemma A_ne : D.A ≠ 0 := (mem_irregular.mp D.irrA).1
lemma B_ne : D.B ≠ 0 := (mem_irregular.mp D.irrB).1
lemma AB_ne : D.A + D.B ≠ 0 := fun he ↦ D.zero_not_mem (he ▸ D.regAB)

lemma histogram_nonneg (hp : 0 < p) : 0 ≤ gram p D.P 0 0 := by
  rw [gram, row_zero, Q_smul_left, map_smul, smul_eq_mul, Q_sum_left]
  refine mul_nonneg (by positivity) (mul_nonneg (by positivity)
    (sum_nonneg fun x _ ↦ ?_))
  rw [map_sum]
  refine sum_nonneg fun y _ ↦ ?_
  rw [Q_D_D hp]
  have hx := D.positive x
  have hy := D.positive y
  apply sub_nonneg.mpr
  rw [abs_of_pos hx, abs_of_pos hy]
  rcases le_total (D.P x) (D.P y) with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    exact (Real.rpow_le_rpow (by linarith) (show -(D.P x - D.P y) ≤ D.P y by linarith)
      hp.le).trans (le_add_of_nonneg_left (by positivity))
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact (Real.rpow_le_rpow (by linarith) (show D.P x - D.P y ≤ D.P x by linarith)
      hp.le).trans (le_add_of_nonneg_right (by positivity))

lemma parseval_bound (hp : 0 < p) :
    (∑ γ, gram p D.P γ γ) ≤ 11/30 * (Fintype.card Y : ℝ) * Q p D.τ D.τ := by
  let n := (Fintype.card Y : ℝ)
  have hn : 0 < n := by unfold n; exact_mod_cast Fintype.card_pos
  rw [sum_gram hp]
  refine (mul_le_mul_of_nonneg_left D.cost (by positivity)).trans ?_
  change 2 * n⁻¹ * (11/10) ≤ 11/30 * n * Q p D.τ D.τ
  have ht : 6 < n ^ 2 * Q p D.τ D.τ := D.head
  field_simp
  nlinarith

lemma mean_bound (hp : 0 < p) :
    gram p D.P 0 0 ≤ 11/30 * (Fintype.card Y : ℝ) * Q p D.τ D.τ := by
  rw [gram_zero hp]
  refine (sub_le_self _ (by positivity)).trans ?_
  rw [← sum_gram hp]; exact D.parseval_bound hp

lemma irregular_bound (hp : 0 < p) :
    (∑ γ ∈ irregular D.good, gram p D.P γ γ) ≤
      (11/30 - 15/16) * (Fintype.card Y : ℝ) * Q p D.τ D.τ := by
  have hsub : D.good ⊆ univ.erase 0 := fun x hx ↦
    mem_erase.mpr ⟨fun he ↦ D.zero_not_mem (he ▸ hx), mem_univ _⟩
  have hsum : (∑ γ ∈ D.good, gram p D.P γ γ) = D.good.card * Q p D.τ D.τ := by
    rw [sum_congr (g := fun _ ↦ Q p D.τ D.τ) rfl (by
      intro f hf; rw [gram,D.regular_row f hf]), sum_const, nsmul_eq_mul]
  have hall := D.parseval_bound hp
  rw [← add_sum_erase _ _ (mem_univ (0:Y))] at hall
  rw [irregular, sum_sdiff_eq_sub hsub, hsum]
  linarith [D.histogram_nonneg hp,mul_le_mul_of_nonneg_right D.density D.energy_pos.le]

/-- Assign a specified positive diagonal to a sign table. Its histogram has
negative energy of magnitude at least three quarters of that diagonal. -/
lemma sign_supply (hp : 4 < p) {γ : Y} (hγ : γ ≠ 0) {w : ℝ} (hw : 0 < w) :
    ∃ a : ℝ, gram p (fun u ↦ a * chi γ u) γ γ = w ∧
      gram p (fun u ↦ a * chi γ u) 0 0 ≤ -(3/4) * w := by
  have hp' : 0 < p := by linarith
  have hpow : (16:ℝ) ≤ 2 ^ p := by
    calc
      _ = (2:ℝ) ^ (4:ℝ) := by norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hp.le
  let a := (2 * w / 2 ^ p) ^ p⁻¹
  have ha : 0 < a := by unfold a; positivity
  have he : 2 ^ p / 2 * |a| ^ p = w := by
    rw [abs_of_pos ha]
    unfold a
    rw [Real.rpow_inv_rpow (by positivity) hp'.ne']
    field_simp
  refine ⟨a, (gram_character_at hp' a hγ).trans he, ?_⟩
  rw [gram_character_zero hp' a hγ, ← he, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- Complete the fixed core through a single character table. -/
theorem extend (D : Seed p Y) (hp : 4 < p) : Nonempty (Core p Y) := by
  let n := (Fintype.card Y : ℝ)
  let E := Q p D.τ D.τ
  have hE : 0 < E := D.energy_pos
  have hn : 2048 ≤ n := D.size
  have hp' : 0 < p := by linarith
  have hn' : 0 < n := by linarith
  obtain ⟨a,ha,hzero⟩ := sign_supply hp D.A_ne (show 0 < n * E / 2 by positivity)
  let U : Label Y → ℝ := fun u ↦ a * chi D.A u
  have hoff (γ : Y) (hg : γ ≠ 0) (hne : γ ≠ D.A) : row U γ = 0 :=
    row_character_off a hg hne
  refine ⟨{ toSeed := D, U := U, zero_regular := ?_, reserve := ?_, mean := ?_ }⟩
  · intro γ hγ
    exact hoff γ (fun h ↦ D.zero_not_mem (h ▸ hγ))
      (fun h ↦ (mem_irregular.mp D.irrA).2 (h ▸ hγ))
  · rw [sum_add_distrib]
    have hu : (∑ γ ∈ irregular D.good, gram p U γ γ) = n * E / 2 := by
      rw [sum_eq_single_of_mem D.A D.irrA]
      · exact ha
      · intro γ hγ hne
        simp [gram, hoff γ (mem_irregular.mp hγ).1 hne]
    rw [hu]
    have hi : (∑ γ ∈ irregular D.good, gram p D.P γ γ) ≤ (11/30 - 15/16) * n * E :=
      D.irregular_bound hp'
    change _ < -20 * E
    linarith [mul_le_mul_of_nonneg_right hn hE.le]
  · have hm : gram p D.P 0 0 ≤ 11/30 * n * E := D.mean_bound hp'
    change gram p U 0 0 ≤ -(3/4) * (n * E / 2) at hzero
    change _ < -8 * E
    linarith [mul_le_mul_of_nonneg_right hn hE.le]

end Seed
end Equilateral.Higher
