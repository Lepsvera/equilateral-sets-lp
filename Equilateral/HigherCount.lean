import Equilateral.HigherProjection
import Equilateral.WalshCompletion
import Equilateral.Counting

/-!
# Completing the exceptional frequencies and counting higher-exponent points

We omit the subspace with core word zero, and use one representative for
each restriction of a translation to that subspace. The loss is exactly
the field order of the core, a constant depending only on the exponent.
-/
noncomputable section
open scoped Classical
open Fintype
namespace Equilateral.Higher
local notation "𝔽" => ZMod 2

private theorem repair {g x z q k m b n : ℕ} (hg : 0 < g)
    (hr : g * b ≤ m * (x * (q*z))) (hi : n * x ≤ g * k^2) :
    2 * n * b ≤ 2 * m * q * (k^2 * z) := by
  apply Nat.le_of_mul_le_mul_left _ hg
  calc
    _ = 2 * n * (g*b) := by ring
    _ ≤ 2 * n * (m * (x * (q*z))) := Nat.mul_le_mul_left _ hr
    _ = 2 * m * q * (n*x) * z := by ring
    _ ≤ 2 * m * q * (g * k^2) * z := by gcongr
    _ = _ := by ring

private theorem total_cost_le {g x z q u k c m b n a : ℕ} (hg : 0 < g)
    (hr : g * b ≤ m * (x * (q*z))) (hi : n * x ≤ g * k^2) (ha : a ≤ c * z) :
    u * (k^2 * q * a) + 2 * n * b ≤ (u * q * c + 2 * m * q) * (k^2 * z) := by
  rw [add_mul]
  refine Nat.add_le_add ?_ (repair hg hr hi)
  exact (Nat.mul_le_mul_left u (Nat.mul_le_mul_left _ ha)).trans (by ring_nf; exact le_rfl)

namespace Charts

variable {Y Z : Type} [Field Y] [Algebra 𝔽 Y] [Fintype Y]
    [AddCommGroup Z] [Module 𝔽 Z] [Fintype Z]
    {s C M : ℕ} {p E R : ℝ} {good : Finset Y}
    (A : Charts p E R C s good Z) (I : Isolator p R M good A.toSchedule)
    {K : Type} [Field K] [Algebra 𝔽 K] [Fintype K]

/-- Number of units of `|K|² |Z|` allocated to all blocks together. -/
def overhead (Y : Type) [Field Y] [Fintype Y] (C M : ℕ) :=
  card Yˣ * card Y * C + 2 * M * card Y

private def zeroCore : (I.X × Z) →ₗ[𝔽] (I.X × (Y × Z)) :=
  LinearMap.id.prodMap (LinearMap.inr 𝔽 Y Z)

private theorem zeroCore_mem (f : I.X × (Y × Z)) :
    f ∈ Set.range (A.zeroCore I) ↔ f.2.1 = 0 := by
  constructor
  · rintro ⟨x,rfl⟩; rfl
  · rintro h
    refine ⟨(f.1,f.2.2), Prod.ext rfl ?_⟩
    exact Prod.ext h.symm rfl

theorem configuration (hp : 0 < p) (hd : A.SpectrumData I) (L : A.LiftData I K) :
    ∃ m, overhead Y C M * (card K ^ 2 * card Z) * 2^s ≤ 8 * overhead Y C M * m ∧
      HasConfig p (overhead Y C M * (card K ^ 2 * card Z)) m := by
  obtain ⟨_,T,hT,hle,heq⟩ := hd
  have hn : 0 < L.count := by
    have h := L.lower
    by_contra! h₀
    rw [Nat.eq_zero_of_le_zero h₀, zero_mul, mul_zero] at h
    exact (by positivity : 0 < card I.G * card K^2).not_ge h
  let : NeZero L.count := ⟨hn.ne'⟩
  have hi : Function.Injective (A.zeroCore I) := by
    intro f f' he
    exact Prod.ext (congrArg (fun z ↦ z.1) he) (congrArg (fun z ↦ z.2.2) he)
  have hlt : card (I.X × Z) < card (I.X × (Y × Z)) := by
    simp only [card_prod]
    exact Nat.mul_lt_mul_of_pos_left (by
      simpa using Nat.mul_lt_mul_of_pos_right (Fintype.one_lt_card (α := Y))
        (Fintype.card_pos (α := Z))) Fintype.card_pos
  have hc := (A.spectrum I L hp).complete_omitting hp hT (A.zeroCore I) hi hlt I.bad
    (by simpa only [A.zeroCore_mem I] using hle) (by simpa only [A.zeroCore_mem I] using heq)
  rw [card_fin,card_prod] at hc
  refine ⟨_, ?_, hc.pad hp.ne' ?_⟩
  · rw [← I.markers]
    calc
      _ = overhead Y C M * (card I.G * card K^2) * card Z := by ring
      _ ≤ overhead Y C M * (8 * (L.count * card I.X)) * card Z :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ L.lower)
      _ = _ := by ring
  · have hr := I.rare
    rw [card_prod,card_prod] at hr
    exact total_cost_le Fintype.card_pos hr L.upper A.kept_cost

/-- The extra `j` bits multiply the budget by exactly `4^j`. -/
def minimumBits := bits I.X + bits (Y × Z)

theorem sequence (hp : 0 < p) (hd : A.SpectrumData I) (j : ℕ) :
    ∃ m, 4^j * (overhead Y C M * ((2^A.minimumBits I)^2 * card Z)) * 2^s ≤
      8 * overhead Y C M * m ∧
      HasConfig p (4^j * (overhead Y C M * ((2^A.minimumBits I)^2 * card Z))) m := by
  have hy : 0 < bits Y := Module.finrank_pos
  obtain ⟨K,_,_,_,hk⟩ := binary_field (A.minimumBits I + j) (by
    rw [minimumBits, bits_prod]; omega)
  obtain ⟨L⟩ := FieldLift.ordinary K (Y × Z) I.align (by
    change A.minimumBits I ≤ bits K
    rw [hk]; omega)
  have h := A.configuration I hp hd L
  have he : overhead Y C M * (card K ^ 2 * card Z) =
      4^j * (overhead Y C M * ((2^A.minimumBits I)^2 * card Z)) := by
    rw [card_bits K, hk, pow_add, show 4^j = ((2:ℕ)^j)^2 from by
      rw [pow_right_comm]; rfl]
    ring
  rwa [he] at h

end Charts
end Equilateral.Higher
