import Equilateral.LowerProjectedChart
import Equilateral.BinarySize
import Equilateral.Counting

/-!
# The size of a subquadratic configuration

Write `h` for the number of marker values. A field of order `q` gives
dimension at most `(6M+14) |D| q² |Z|`, including the diagonal repair,
and at least `h |D| q² |Z| / 8` points.
-/
noncomputable section
open scoped Classical
open Fintype
namespace Equilateral.Lower
local notation "𝔽" => ZMod 2

private theorem repair_size {n w r g z q : ℕ} (hw : 0 < w) (hg : g ≤ w)
    (hu : n * (w*w * (r*g)) ≤ g * q^2) :
    n * w * (r*g*z) ≤ q^2 * z := by
  apply Nat.le_of_mul_le_mul_left _ hw
  calc
    _ = n * (w*w * (r*g)) * z := by ring
    _ ≤ g * q^2 * z := Nat.mul_le_mul_right _ hu
    _ ≤ w * q^2 * z := by gcongr
    _ = _ := by ring

private theorem enough_points {n w r g z q : ℕ}
    (hl : g * q^2 ≤ 8 * (n * (w*w * (r*g)))) (M : ℕ) :
    w^2 * ((6*M+14) * (q^2 * z)) * g ≤
      8 * (6*M+14) * (n * (w^2 * w^2 * (r*g*z))) := by
  calc
    _ = ((6*M+14) * (w^2 * z)) * (g * q^2) := by ring
    _ ≤ ((6*M+14) * (w^2 * z)) * (8 * (n * (w*w * (r*g)))) :=
      Nat.mul_le_mul_left _ hl
    _ = _ := by ring

variable {W D R G Z K C : Type} [Field W] [Module 𝔽 W] [Fintype W]
    [Field D] [CharP D 2] [Module 𝔽 D] [Fintype D]
    [AddCommGroup R] [Module 𝔽 R] [Fintype R]
    [AddCommGroup G] [Module 𝔽 G] [Fintype G]
    [AddCommGroup Z] [Module 𝔽 Z] [Fintype Z]
    [Field K] [Algebra 𝔽 K] [Fintype K]
    [Fintype C] {p T : ℝ} {supp : C → Z → Prop}
    {U : C → Type} [∀ c, AddCommGroup (U c)] [∀ c, Module 𝔽 (U c)] [∀ c, Fintype (U c)]
    {M : ℕ}

def dimension (M d q z : ℕ) := d * ((6*M+14) * (q^2 * z))

theorem LocalChart.configuration (A : LocalChart W R G Z C p T supp) (B : Frame W D)
    (L : Guard W R G Z K) (π : ∀ c, Z →ₗ[𝔽] U c)
    (hinj : ∀ c, Set.InjOn (π c) {z | supp c z}) (hcost : ∑ c, card (U c) ≤ M * card Z)
    (hp : 0 < p) (hT : 0 < T) (hd : card D = card W ^ 2) (hg : card G ≤ card W) :
    ∃ m, dimension M (card D) (card K) (card Z) * card G ≤ 8 * (6*M+14) * m ∧
      HasConfig p (dimension M (card D) (card K) (card Z)) m := by
  have lo := L.lower
  have hi := L.upper
  simp only [Main,card_prod] at lo hi
  have hn : 0 < L.count := by
    by_contra! hh
    have hx := Nat.eq_zero_of_le_zero hh
    rw [hx,zero_mul,mul_zero] at lo
    exact (by positivity : 0 < card G * card K ^ 2).not_ge lo
  let : NeZero L.count := ⟨hn.ne'⟩
  have hrepair : card (Fin L.count) * card W * card ((R × G) × Z) ≤ card K^2 * card Z := by
    rw [card_fin, card_prod, card_prod]
    exact repair_size Fintype.card_pos hg hi
  have h := B.assemble_le hp hT A.diagonal (A.chart_spectrum L π hinj hp) hrepair
  simp only [card_fin, card_prod] at h
  refine ⟨_, ?_, h.pad hp.ne' ?_⟩
  · rw [hd]
    exact enough_points lo M
  · unfold dimension
    apply Nat.mul_le_mul_left
    calc
      _ ≤ 6 * (card K ^ 2 * (M * card Z)) + 14 * (card K ^ 2 * card Z) := by gcongr
      _ = _ := by ring

/-- First permitted dimension of the ambient field. -/
def fieldBits (W R G Z : Type) [AddCommGroup W] [Module 𝔽 W]
    [AddCommGroup R] [Module 𝔽 R] [AddCommGroup G] [Module 𝔽 G]
    [AddCommGroup Z] [Module 𝔽 Z] :=
  bits (Main W R G) + bits Z + bits (G × Z) ^ 2

theorem LocalChart.sequence (A : LocalChart W R G Z C p T supp) (B : Frame W D)
    (π : ∀ c, Z →ₗ[𝔽] U c) (hinj : ∀ c, Set.InjOn (π c) {z | supp c z})
    (hcost : ∑ c, card (U c) ≤ M * card Z) (hp : 0 < p) (hT : 0 < T)
    (hd : card D = card W ^ 2) (hg : 0 < bits (G × Z)) (hw : bits (G × Z) ≤ bits W)
    (j : ℕ) :
    ∃ m, (4^j * dimension M (card D) (2 ^ fieldBits W R G Z) (card Z)) * card G ≤
      8 * (6*M+14) * m ∧
      HasConfig p (4^j * dimension M (card D) (2 ^ fieldBits W R G Z) (card Z)) m := by
  obtain ⟨K, _, _, _, hk⟩ := binary_field (fieldBits W R G Z + j) (by
    unfold fieldBits
    positivity)
  obtain ⟨L⟩ := guard_exists (W := W) (R := R) K hg hw (by
    change fieldBits W R G Z ≤ bits K
    rw [hk]; omega)
  have hg' : card G ≤ card W := by
    rw [bits_prod] at hw
    rw [card_bits G, card_bits W]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h := A.configuration B L π hinj hcost hp hT hd hg'
  have he : dimension M (card D) (card K) (card Z) =
      4^j * dimension M (card D) (2 ^ fieldBits W R G Z) (card Z) := by
    rw [card_bits K, hk, pow_add, show 4^j = ((2:ℕ)^j)^2 from by
      rw [pow_right_comm]; rfl]
    unfold dimension
    ring
  rwa [he] at h

end Equilateral.Lower
