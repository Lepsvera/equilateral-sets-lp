import Equilateral.LowerCover
import Equilateral.WalshBasic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# A homogeneous binary decoding system

The two visible measurements of a hidden field word lose a single bit. A cycle
of equations recovers this bit except on the line s = 0. We use a full extension
field word for the cycle, so the three unknowns are of the same type. This
makes homogenization a single operation on the triple.
-/

noncomputable section

open scoped Classical

namespace Equilateral.Lower

abbrev Bit := ZMod 2

/-- A convenient way to specify a binary linear map by additivity. -/
def binaryMap {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [Module Bit X] [Module Bit Y] (f : X → Y)
    (hf : ∀ x y, f (x + y) = f x + f y) : X →ₗ[Bit] Y :=
  AddMonoidHom.toZModLinearMap 2 (AddMonoidHom.mk' f hf)

@[simp] theorem binaryMap_apply {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [Module Bit X] [Module Bit Y] (f : X → Y)
    (hf : ∀ x y, f (x + y) = f x + f y) (x : X) :
    binaryMap f hf x = f x := rfl

theorem bit_cases (t : Bit) : t = 0 ∨ t = 1 := by revert t; decide

/-- Cyclic indices for a nonempty binary word. -/
abbrev Bits (m : ℕ) := ZMod (m + 1) → Bit

variable {m : ℕ} {W D : Type} [Field W] [Field D] [Module Bit W] [Module Bit D]

namespace Cycle

variable (b : D ≃ₗ[Bit] Bits m)

/-- The constant part of the cyclic equations. -/
def base (v : D) : D := b.symm fun j ↦ b v j + b v (j+1)

/-- The bilinear part of the cyclic equations. -/
def gate (s v : D) : D := b.symm fun j ↦ b s j * b v (j+1)

def constant (t : Bit) : D := b.symm fun _ ↦ t

@[simp] theorem bits_constant (t : Bit) (j : ZMod (m+1)) :
    b (constant b t) j = t := by simp [constant]

@[simp] theorem base_zero : base b 0 = 0 := by simp [base]; rfl

@[simp] theorem gate_zero (v : D) : gate b 0 v = 0 := by simp [gate]; rfl

@[simp] theorem gate_zero' (s : D) : gate b s 0 = 0 := by simp [gate]; rfl

theorem base_add (v v' : D) : base b (v + v') = base b v + base b v' := by
  apply b.injective
  ext j
  simp [base]
  ring

theorem gate_add (s s' v : D) : gate b (s+s') v = gate b s v + gate b s' v := by
  apply b.injective
  ext j
  simp [gate, add_mul]

theorem gate_add' (s v v' : D) : gate b s (v+v') = gate b s v + gate b s v' := by
  apply b.injective
  ext j
  simp [gate, mul_add]

theorem constant_add (t t' : Bit) :
    constant b (t+t') = constant b t + constant b t' := by
  apply b.injective
  ext j
  simp

@[simp] theorem base_constant (t : Bit) : base b (constant b t) = 0 := by
  apply b.injective
  ext j
  simp [base, CharTwo.add_self_eq_zero]

theorem gate_constant (s : D) (t : Bit) : gate b s (constant b t) = t • s := by
  apply b.injective
  ext j
  simp [gate, mul_comm]

/-- A nonzero homogeneous solution forces all the bits to be one and s to vanish. -/
theorem kernel (s v : D) (h : base b v + gate b s v = 0) :
    v = 0 ∨ (s = 0 ∧ ∀ j, b v j = 1) := by
  by_cases hv : v = 0
  · exact Or.inl hv
  right
  have step (i : ZMod (m+1)) (hi : b v i = 1) :
      b s i = 0 ∧ b v (i+1) = 1 := by
    have h0 := congrArg (fun y ↦ b y i) h
    simp only [map_add, Pi.add_apply, base, gate, LinearEquiv.apply_symm_apply, map_zero,
      Pi.zero_apply, hi] at h0
    rcases bit_cases (b s i) with hs | hs <;>
      rcases bit_cases (b v (i+1)) with ht | ht <;>
      simp [hs, ht, CharTwo.add_self_eq_zero] at h0 ⊢
  have : ∃ i, b v i = 1 := by
    by_contra! h'
    apply hv
    apply b.injective
    ext i
    simpa using (bit_cases (b v i)).resolve_right (h' i)
  obtain ⟨i, hi⟩ := this
  have hiter (n : ℕ) : b v (i + n) = 1 := by
    induction n with
    | zero => simpa
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact (step _ ih).2
  have hall (j : ZMod (m+1)) : b v j = 1 := by
    simpa [ZMod.natCast_zmod_val] using hiter (j-i).val
  refine ⟨b.injective ?_, hall⟩
  ext i
  simpa using (step i (hall i)).1

end Cycle

/-- There is a binary functional nonzero at one, and its value there must be one. -/
theorem exists_tau : ∃ τ : Label W, τ 1 = 1 := by
  obtain ⟨τ, hτ⟩ := Module.Projective.exists_dual_ne_zero Bit (one_ne_zero : (1 : W) ≠ 0)
  exact ⟨τ, (bit_cases _).resolve_left hτ⟩

/-- A finite field admits binary coordinates in a nonempty cyclic list. -/
theorem exists_bits [Fintype D] : ∃ m : ℕ, Nonempty (D ≃ₗ[Bit] Bits m) := by
  have hk : Module.finrank Bit D ≠ 0 := Module.finrank_pos.ne'
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk
  let e : Fin (m+1) ≃ ZMod (m+1) := Fintype.equivOfCardEq (by simp)
  exact ⟨m, ⟨((Module.finBasisOfFinrankEq Bit D hm).reindex e).equivFun⟩⟩

namespace Frame

/-- Ring coordinates of the three unknowns are (measurement pair, cycle, recovered word). -/
abbrev Triple (D : Type) := D × D × D

/-- The square homogeneous system has a second copy of the triple. -/
abbrev Space (D : Type) := Triple D × Triple D

variable (A : Frame W D) (b : D ≃ₗ[Bit] Bits m)
variable (τ : Label W)

omit [Module Bit W] [Module Bit D] in
theorem e_symm_add (a a' : D) :
    A.e.symm (a+a') = A.e.symm a + A.e.symm a' := by
  apply A.e.injective
  rw [A.e_add]
  simp

omit [Module Bit W] [Module Bit D] in
@[simp] theorem e_symm_zero : A.e.symm 0 = (0,0) :=
  A.e.symm_apply_eq.mpr A.e_zero.symm

omit [Module Bit W] [Module Bit D] in
theorem e_ne_zero {u : W × W} (hu : u ≠ 0) : A.e u ≠ 0 := by
  intro hz
  exact hu (A.e.injective (hz.trans A.e_zero.symm))

/-- The part of the decoder independent of the macro frequency. -/
def constPart (y : Triple D) : Triple D :=
  (y.1, Cycle.base b y.2.1, y.1 + A.φ ((b y.2.1 0) • (1 : W)))

/-- The part of the decoder bilinear in the macro frequency and the unknown. -/
def linPart (u : W × W) (y : Triple D) : Triple D :=
  (0, Cycle.gate b (A.φ u.2) y.2.1 +
      A.φ (u.2 * (A.e.symm y.1).1 + u.1 * (A.e.symm y.1).2), A.e u * y.2.2)

theorem constPart_add (y y' : Triple D) :
    A.constPart b (y+y') = A.constPart b y + A.constPart b y' := by
  ext <;> simp [constPart, Cycle.base_add, add_smul]
  abel

omit [Module Bit W] in
theorem linPart_add (u v : W × W) (y : Triple D) :
    A.linPart b (u+v) y = A.linPart b u y + A.linPart b v y := by
  ext <;> simp [linPart, Cycle.gate_add, A.e_add, add_mul]
  abel

omit [Module Bit W] in
theorem linPart_add' (u : W × W) (y y' : Triple D) :
    A.linPart b u (y+y') = A.linPart b u y + A.linPart b u y' := by
  ext <;> simp [linPart, Cycle.gate_add', A.e_symm_add, mul_add]
  abel

/-- Homogenization replaces the constant part with its value at γ times a new word. -/
def sys [CharP D 2] (u : W × W) : Space D →ₗ[Bit] Space D :=
  binaryMap (fun y ↦ (A.constPart b (A.e u • y.2) + A.linPart b u y.1,
    A.e u • y.1 - A.e u ^ 2 • y.2)) (by
      intro y y'
      simp only [Prod.fst_add, Prod.snd_add, smul_add, A.constPart_add, A.linPart_add']
      exact Prod.ext (add_add_add_comm _ _ _ _) (by simp; abel))

variable [CharP D 2]

theorem sys_add (u v : W × W) (y : Space D) :
    A.sys b (u+v) y = A.sys b u y + A.sys b v y := by
  simp only [sys, binaryMap_apply, A.e_add, CharTwo.add_sq, add_smul, A.constPart_add,
    A.linPart_add]
  exact Prod.ext (add_add_add_comm _ _ _ _) (by simp; abel)

@[simp] theorem sys_zero (y : Space D) : A.sys b 0 y = 0 := by
  have h := A.sys_add b 0 0 y
  rw [add_zero] at h
  exact (add_left_cancel ((add_zero _).trans h)).symm

/-- The two measurements occupy one word of the quadratic extension. -/
def measurements (u : W × W) (w : W) : D :=
  A.e (u.1 * w + τ (u.1 * w) • (1 : W), u.2 * w)

/-- Only the first block of the linear system receives a nonzero input. -/
def source (u : W × W) (w : W) : Space D :=
  ((A.measurements τ u w, 0, 0), 0)

omit [Module Bit D] [CharP D 2] in
theorem source_add (u v : W × W) (w : W) :
    A.source τ (u+v) w = A.source τ u w + A.source τ v w := by
  ext <;> simp [source, measurements, A.expansion, add_mul, mul_add, add_smul]
  abel

omit [Module Bit D] [CharP D 2] in
theorem source_add' (u : W × W) (w w' : W) :
    A.source τ u (w+w') = A.source τ u w + A.source τ u w' := by
  ext <;> simp [source, measurements, A.expansion, mul_add, add_smul]
  abel

/-- The unhomogenized solution associated with the hidden word. -/
def witness (u : W × W) (w : W) : Triple D :=
  (A.measurements τ u w, Cycle.constant b (τ (u.1 * w)), A.φ w)

/-- A particular solution, depending linearly on the hidden word. -/
def answer (u : W × W) (w : W) : Space D :=
  (A.witness b τ u w, (A.e u)⁻¹ • A.witness b τ u w)

omit [CharP D 2] in
theorem answer_add (u : W × W) (w w' : W) :
    A.answer b τ u (w+w') = A.answer b τ u w + A.answer b τ u w' := by
  have hm : A.measurements τ u (w+w') = A.measurements τ u w + A.measurements τ u w' :=
    congrArg (fun z : Space D ↦ z.1.1) (A.source_add' τ u w w')
  have h : A.witness b τ u (w+w') = A.witness b τ u w + A.witness b τ u w' := by
    ext <;> simp [witness, hm, mul_add, Cycle.constant_add]
  unfold answer
  rw [h, smul_add]
  rfl

omit [CharP D 2] in
@[simp] theorem answer_recovered (u : W × W) (w : W) :
    (A.answer b τ u w).1.2.2 = A.φ w := rfl

omit [CharP D 2] in
private theorem mix_bit [CharP W 2] (a s w : W) (t : Bit) :
    A.φ (s * (a * w + t • (1 : W)) + a * (s * w)) = t • A.φ s := by
  rcases bit_cases t with rfl | rfl
  · rw [zero_smul, add_zero, mul_left_comm s a, CharTwo.add_self_eq_zero, map_zero, zero_smul]
  · rw [one_smul, mul_add, mul_one, mul_left_comm s a, add_right_comm,
      CharTwo.add_self_eq_zero, zero_add, one_smul]

omit [Module Bit D] in
private theorem mix_recovery (a s w : W) (t : Bit) :
    A.e (a * w + t • (1 : W), s * w) + A.φ (t • (1 : W)) + A.e (a,s) * A.φ w = 0 := by
  simp only [A.expansion, map_add, map_mul]
  have h : ((A.φ a * A.φ w + A.φ (t • (1 : W))) + A.θ * (A.φ s * A.φ w)) +
      A.φ (t • (1 : W)) + (A.φ a + A.θ * A.φ s) * A.φ w =
      (A.φ (t • (1 : W)) + A.φ (t • (1 : W))) +
      ((A.φ a + A.θ * A.φ s) * A.φ w + (A.φ a + A.θ * A.φ s) * A.φ w) := by ring
  rw [h, CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero]

theorem answer_solves [CharP W 2] {u : W × W} (hu : u ≠ 0) (w : W) :
    A.sys b u (A.answer b τ u w) = A.source τ u w := by
  have hγ := A.e_ne_zero hu
  have hc (y : Triple D) : A.e u ^ 2 • ((A.e u)⁻¹ • y) = A.e u • y := by
    rw [pow_two, mul_smul, smul_inv_smul₀ hγ]
  simp only [sys, binaryMap_apply, answer, hc, smul_inv_smul₀ hγ, sub_self, source]
  refine Prod.ext ?_ rfl
  refine Prod.ext (add_zero _) (Prod.ext ?_ ?_)
  · simp only [constPart, linPart, witness, measurements, Equiv.symm_apply_apply,
      Cycle.base_constant, Cycle.gate_constant, A.mix_bit, CharTwo.add_self_eq_zero,
      Prod.fst_add, Prod.snd_add]
  · change A.measurements τ u w + A.φ (b (Cycle.constant b (τ (u.1 * w))) 0 • (1 : W)) +
        A.e u * A.φ w = 0
    rw [Cycle.bits_constant]
    exact A.mix_recovery u.1 u.2 w (τ (u.1 * w))

/-- The distinguished binary coordinate separates solutions on the exceptional line. -/
def branchBit : Space D →ₗ[Bit] Bit :=
  binaryMap (fun y ↦ b y.1.2.1 0) (by intro y y'; simp)

theorem sys_kernel {u : W × W} (hu : u ≠ 0) {y : Space D} (hy : A.sys b u y = 0) :
    y = 0 ∨ (u.2 = 0 ∧ branchBit b y = 1) := by
  have hγ := A.e_ne_zero hu
  have h0 : A.e u • y.1 - A.e u ^ 2 • y.2 = 0 := congrArg Prod.snd hy
  rw [sub_eq_zero, pow_two, mul_smul] at h0
  have he : y.1 = A.e u • y.2 := by
    simpa only [inv_smul_smul₀ hγ] using congrArg (fun z : Triple D ↦ (A.e u)⁻¹ • z) h0
  have hm : A.constPart b (A.e u • y.2) + A.linPart b u y.1 = 0 := congrArg Prod.fst hy
  rw [← he] at hm
  have hfst : y.1.1 = 0 := by
    simpa [constPart, linPart] using congrArg Prod.fst hm
  have hcyc : Cycle.base b y.1.2.1 + Cycle.gate b (A.φ u.2) y.1.2.1 = 0 := by
    simpa [constPart, linPart, hfst] using congrArg (fun z : Triple D ↦ z.2.1) hm
  rcases Cycle.kernel b _ _ hcyc with hv | ⟨hs, hv⟩
  · left
    have hr : A.e u * y.1.2.2 = 0 := by
      simpa [constPart, linPart, hfst, hv] using congrArg (fun z : Triple D ↦ z.2.2) hm
    have hf : y.1 = 0 := Prod.ext hfst (Prod.ext hv ((mul_eq_zero.mp hr).resolve_left hγ))
    rw [hf] at he
    exact Prod.ext hf (by
      change y.2 = 0
      simpa only [inv_smul_smul₀ hγ, smul_zero] using
        congrArg (fun z : Triple D ↦ (A.e u)⁻¹ • z) he.symm)
  · exact Or.inr ⟨A.φ.injective (hs.trans (map_zero _).symm), hv 0⟩

/-- The system on a regular frequency is invertible for every source term. -/
theorem sys_bijective [Fintype D] {u : W × W} (hs : u.2 ≠ 0) :
    Function.Bijective (A.sys b u) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, rfl⟩
  intro x y hxy
  have hu : u ≠ 0 := fun hz ↦ hs (congrArg Prod.snd hz)
  have h : A.sys b u (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  exact sub_eq_zero.mp ((A.sys_kernel b hu h).resolve_right (fun h ↦ hs h.1))

/-- Every nonzero macro frequency has at most two solutions to every affine system. -/
theorem card_solutions [Fintype D] {u : W × W} (hu : u ≠ 0) (ξ : Space D) :
    Fintype.card {y : Space D // A.sys b u y = ξ} ≤ 2 := by
  let f : {y : Space D // A.sys b u y = ξ} → Bit := fun y ↦ branchBit b y.val
  have hi : Function.Injective f := by
    intro x y hxy
    have h : A.sys b u (x.val - y.val) = 0 := by rw [map_sub, x.property, y.property, sub_self]
    have he : branchBit b (x.val - y.val) = 0 := by
      rw [map_sub, show branchBit b x.val = branchBit b y.val from hxy, sub_self]
    apply Subtype.ext
    exact sub_eq_zero.mp ((A.sys_kernel b hu h).resolve_right
      (fun h ↦ zero_ne_one (he.symm.trans h.2)))
  exact (Fintype.card_le_of_injective f hi).trans (by simp [Bit])

theorem translate_solution [CharP W 2] {u : W × W} (hu : u ≠ 0)
    (w : W) (y₀ ξ : Space D) :
    A.sys b u (y₀ + A.answer b τ u w) = ξ + A.source τ u w ↔ A.sys b u y₀ = ξ := by
  rw [map_add, A.answer_solves b τ hu, add_left_inj]

omit [CharP D 2] in
/-- The hidden part of the first address is a binary linear map to macro labels. -/
def hidden (α : Label (Space D)) : W →ₗ[Bit] Label (W × W) :=
  binaryMap (fun w ↦ binaryMap (fun u : W × W ↦ α (A.source τ u w) + τ (u.1 * w)) (by
    intro u v
    simp [A.source_add, add_mul]
    abel)) (by
      intro w w'
      apply LinearMap.ext
      intro u
      simp [A.source_add', mul_add]
      abel)

omit [CharP D 2] in
/-- At (1/w,0), the two measurements of w vanish but the extra bit is one. -/
theorem hidden_injective [CharP W 2] (hτ : τ 1 = 1) (α : Label (Space D)) :
    Function.Injective (A.hidden τ α) := by
  intro w w' he
  by_contra hw
  have hΔ := sub_ne_zero.mpr hw
  have hz : A.hidden τ α (w-w') = 0 := by rw [map_sub, he, sub_self]
  have h := DFunLike.congr_fun hz ((w-w')⁻¹, 0)
  simp [hidden, source, measurements, inv_mul_cancel₀ hΔ, hτ,
    CharTwo.add_self_eq_zero] at h
  change α 0 + 1 = 0 at h
  simp at h

omit [CharP D 2] in
/-- Adding an arbitrary visible phase preserves address separation. -/
theorem addresses_injective [CharP W 2] (hτ : τ 1 = 1) (α : Label (Space D))
    (r : Label (W × W)) : Function.Injective (fun w ↦ r + A.hidden τ α w) := by
  intro w w' hw
  exact A.hidden_injective τ hτ α (add_left_cancel hw)

end Frame

end Equilateral.Lower
