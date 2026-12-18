import Equilateral.LowerProfile
import Equilateral.Dilation
import Equilateral.WalshMarker
import Equilateral.NegativeType

/-!
# Normalizing a channel

A nonzero frequency gain can be cancelled at the level of energy by a
single dilation of every scalar in the channel. The normalized marker sums
then have equal self-pairings and zero mixed pairing. An exceptional row
has at most two such summands.
-/

noncomputable section
open scoped Classical
open Finset

namespace Equilateral.Lower

/-- The amplitude that compensates for a positive frequency gain a. -/
def rescale (p a : ℝ) : ℝ := ((a*a)⁻¹) ^ p⁻¹

def normalize (p a : ℝ) : Atom →ₗ[ℝ] Atom := a • dilate (rescale p a)

theorem normalize_apply (p a : ℝ) (μ : Atom) :
    normalize p a μ = a • dilate (rescale p a) μ := rfl

theorem Q_normalize {p a : ℝ} (hp : 0 < p) (ha : 0 < a) (μ ν : Atom) :
    Q p (normalize p a μ) (normalize p a ν) = Q p μ ν := by
  have h : 0 < rescale p a := by unfold rescale; positivity
  rw [normalize_apply, normalize_apply, Q_smul_left, map_smul, smul_eq_mul,
    Q_dilate_pos p h, rescale, Real.rpow_inv_rpow (by positivity) hp.ne',
    ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

@[simp] theorem mass_after_dilate (a : ℝ) (μ : Atom) :
    mass (dilate a μ) = mass μ := by
  have h : mass.comp (dilate a) = mass := by
    ext x
    simp [dilate, mass, dirac]
  exact DFunLike.congr_fun h μ

theorem row_mul {F : Type} [AddCommGroup F] [Module (ZMod 2) F] [Fintype F]
    (a : ℝ) (P : Label F → ℝ) (f : F) :
    row (fun u ↦ a * P u) f = dilate a (row P f) := by
  simp [row]

namespace Profile

variable {K I E C : Type} [AddCommGroup I] [Module (ZMod 2) I] [Fintype I]
    [AddCommGroup E] [Module (ZMod 2) E] [Fintype E] [DecidableEq K]
    (R : Profile K I E C)

/-- A single normalized marker sum. The three signs encode a common phase,
a channel phase and the Walsh marker, respectively. -/
def packet (p : ℝ) (a : C → ℝ) (ε : I → ℝ) (δ : C → ℝ)
    (ρ : Label I → ℝ) (β : Tag E) (g : Label I) (c : C) : Atom :=
  normalize p (a c) ((ρ g * δ c) • ∑ i, (ε i * chi i g) • R.v β i c)

theorem packet_mass (p : ℝ) (a : C → ℝ) (ε : I → ℝ) (δ : C → ℝ)
    (ρ : Label I → ℝ) (β : Tag E) (g : Label I) (c : C) :
    mass (R.packet p a ε δ ρ β g c) = 0 := by
  have hm (i : I) : mass (R.v β i c) = 0 := by
    cases h : R.lookup c <;> simp [v, readTag, h]
  simp [packet, normalize_apply, hm]

theorem packet_support (p : ℝ) (a : C → ℝ) (ε : I → ℝ) (δ : C → ℝ)
    (ρ : Label I → ℝ) (β : Tag E) (g : Label I) (c : C)
    (h : R.packet p a ε δ ρ β g c ≠ 0) : R.Supported c β := by
  by_contra h'
  unfold Supported at h'
  push Not at h'
  exact h (by simp [packet, h'])

theorem packet_orthogonal [Fintype C] {p T : ℝ} (hp : 0 < p) (ho : R.Orthogonal p T)
    (a : C → ℝ) (ε : I → ℝ) (δ : C → ℝ) (ρ : Label I → ℝ)
    (ha : ∀ c, 0 < a c) (hε : ∀ i, ε i * ε i = 1) (hδ : ∀ c, δ c * δ c = 1)
    (hρ : ∀ g, ρ g * ρ g = 1) (β : Tag E) (g g' : Label I) :
    (∑ c, Q p (R.packet p a ε δ ρ β g c) (R.packet p a ε δ ρ β g' c)) =
      if g = g' then (Fintype.card I : ℝ) * T else 0 := by
  let W (j : Label I) (c : C) := ∑ i, (ε i * chi i j) • R.v β i c
  have hh (c : C) : Q p (R.packet p a ε δ ρ β g c) (R.packet p a ε δ ρ β g' c) =
      (ρ g * ρ g') * Q p (W g c) (W g' c) := by
    rw [packet, packet, Q_normalize hp (ha c), Q_smul_left, map_smul, smul_eq_mul,
      ← mul_assoc, mul_mul_mul_comm (ρ g), hδ, mul_one]
  simp_rw [hh]
  rw [← mul_sum]
  have hm : (∑ c, Q p (W g c) (W g' c)) =
      if g = g' then (Fintype.card I : ℝ) * T else 0 :=
    marker_sum _ (ho β) ε hε g g'
  rw [hm]
  split
  next he => rw [he, hρ, one_mul]
  next => rw [mul_zero]

end Profile

/-- The elementary two-branch estimate only uses positivity on mass-zero rows. -/
theorem two_branches {X C : Type} [Fintype C] {p T : ℝ} (hp : 0 < p)
    (hq : p < 2) (hT : 0 ≤ T) (s : Finset X) (hs : s.card ≤ 2) (f : X → C → Atom)
    (hm : ∀ x c, mass (f x c) = 0) (he : ∀ x, ∑ c, Q p (f x c) (f x c) = T) :
    ∑ c, Q p (∑ x ∈ s, f x c) (∑ x ∈ s, f x c) ≤ 4*T := by
  have : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 := by omega
  rcases this with h | h | h
  · rw [card_eq_zero.mp h]
    simp [hT]
  · obtain ⟨x, rfl⟩ := card_eq_one.mp h
    simp only [sum_singleton, he]
    linarith
  · obtain ⟨x,y, hxy, rfl⟩ := card_eq_two.mp h
    simp only [sum_pair hxy]
    have hsum := sum_le_sum (s := univ) fun c _ ↦ Q_add_le hp hq (hm x c) (hm y c)
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, he, he] at hsum
    linarith

end Equilateral.Lower
