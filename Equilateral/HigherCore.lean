import Equilateral.HigherCoreData
import Equilateral.HigherPhysical
import Equilateral.HigherDecay
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Existence of a fixed scalar core for every higher window

The parameters are chosen before the stage count. In particular the field
used for the core has size depending on the exponent alone.
-/

noncomputable section
open Finset Filter
open scoped Classical
namespace Equilateral.Higher

local notation "𝔽" => ZMod 2
variable {ι L : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Field L] [Fintype L] [Algebra 𝔽 L]
  {p : ℝ}

lemma scalar_seed (hp : 4 < p) {v : ι → ℝ} (hv : ∀ i, 0 < v i)
    {S : Finset L} (h₀ : 0 ∈ S) (h₁ : 1 ∈ S) (hJ : 2 ≤ (S.card:ℝ))
    (hsize : 2048 ≤ Fintype.card L)
    (hd : 16 * Fintype.card ι * S.card ≤ Fintype.card L)
    {B : ℝ} (hq : (Fintype.card L : ℝ) = B * S.card)
    (hcap : cap p B v S.card ≤ 11/10)
    (he : 6 < Q p (productPacket v hJ).atoms (productPacket v hJ).atoms)
    (hc : (productPacket v hJ).Cancels p ⌊p⌋₊) :
    Nonempty (Seed p (ProductSpace ι L)) := by
  let n := (Fintype.card (ProductSpace ι L) : ℝ)
  have hn : 2048 ≤ n := by
    unfold n ProductSpace
    rw [Fintype.card_fun, Fintype.card_prod, ← sq]
    exact_mod_cast hsize.trans ((Nat.le_self_pow two_ne_zero _).trans
      (Nat.le_self_pow (Fintype.card_ne_zero (α := ι)) _))
  have hn' : 0 < n := by linarith
  have hd' : 15/16 * n ≤ (regular ι S).card := regular_count S hd (card_le_univ _)
  have hg : (regular ι S).Nonempty := by
    have : 0 < ((regular ι S).card : ℝ) := by linarith
    exact card_pos.mp (by exact_mod_cast this)
  obtain ⟨f,hf⟩ := hg
  obtain ⟨A,A',hA,hA',hgA,hgA',hsum⟩ := split_regular h₀ h₁ hf
  let P := productPacket v hJ
  let τ := n⁻¹ • P.atoms
  have ht : Q p τ τ = n⁻¹ ^ 2 * Q p P.atoms P.atoms := by
    rw [show τ = n⁻¹ • P.atoms by rfl, Q_smul_left, map_smul, smul_eq_mul, sq, mul_assoc]
  have ht' : (fun t ↦ Q p τ (dilate t τ)) =
      (fun t ↦ n⁻¹ ^ 2 * profile p P.atoms t) := by
    funext t
    unfold τ profile
    rw [Q_smul_left, map_smul, map_smul, smul_eq_mul, sq, mul_assoc]
  refine ⟨{ P := primary S v, positive := primary_pos hJ v
            cost := (primary_cost hJ (by linarith : 0 < p) hv hq).trans hcap
            good := regular ι S, size := hn, density := hd', zero_not_mem := zero_not_regular h₀
            τ := τ, regular_row := fun _ h ↦ primary_regular hJ h₀ h v, head := ?_
            A := A, B := A', irrA := mem_irregular.mpr ⟨hA,hgA⟩
            irrB := mem_irregular.mpr ⟨hA',hgA'⟩, regAB := hsum.symm ▸ hf
            smooth := ?_, decay := ?_ }⟩
  · change 6 < n^2 * Q p τ τ
    rw [ht, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hn'.ne', one_pow, one_mul]
    exact he
  · rw [ht']
    exact contDiff_const.mul (P.profile_smooth (by linarith))
  · obtain ⟨C,hC,hb⟩ := P.profile_control (by linarith : 2 ≤ p) hc
    refine ⟨n⁻¹ ^ 2 * C, by positivity, fun t ht h4 ↦ ?_⟩
    have hprof : Q p τ (dilate t τ) = n⁻¹ ^ 2 * profile p P.atoms t := congrFun ht' t
    rw [hprof, abs_mul, abs_of_nonneg (sq_nonneg _), mul_assoc]
    exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right (abs_nonneg _)).trans
      (hb t ht h4)) (by positivity)

/-- Choose a binary field large enough to hold all marked directions.
The ratio between field size and the number of directions is held fixed
while both tend to infinity through powers of two. -/
theorem exists_seed {r : ℕ} (hr : 2 ≤ r) (he : Even r)
    (hp : 2 * (r:ℝ) < p) (hq : p < 2 * (r:ℝ) + 2) :
    ∃ (Y : Type) (_ : AddCommGroup Y) (_ : Module 𝔽 Y) (_ : Fintype Y),
      Nonempty (Seed p Y) := by
  let m := ⌊p⌋₊
  have h₂ : 2 ≤ (r:ℝ) := by exact_mod_cast hr
  have hp' : 4 < p := by linarith
  have hm : (m:ℝ) ≤ p := Nat.floor_le (by linarith)
  have hm' : r ≤ m := Nat.le_floor (by linarith)
  let I := ↥(orders p m)
  let v : I → ℝ := fun i ↦ i.val
  let : Nonempty I := ⟨⟨1,order_one (by linarith) (by omega)⟩⟩
  have hv (i : I) : 0 < v i := (order_range hp hq hm i).1
  obtain ⟨d,hd⟩ := pow_unbounded_of_one_lt (16 * Fintype.card I + 2048) (by decide : 1 < (2:ℕ))
  let B := (2:ℝ)^d
  obtain ⟨x,hx⟩ := eventually_atTop.mp (product_estimates hr he hp hq hm hm' B)
  obtain ⟨s,hs⟩ := pow_unbounded_of_one_lt (max x 2) (show (1:ℝ)<2 by norm_num)
  have hs₁ : 2 ≤ (2:ℕ)^s := by
    exact_mod_cast ((le_max_right x 2).trans hs.le)
  have hds : d + s ≠ 0 := by
    intro h
    have hz : s = 0 := by omega
    simp [hz] at hs₁
  let L := GaloisField 2 (d+s)
  let : Fintype L := Fintype.ofFinite L
  have hL : Fintype.card L = 2^d * 2^s := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 _ hds, pow_add]
  have hL' : 2^s ≤ Fintype.card L := by
    rw [hL]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  obtain ⟨S,hS,_,hcard⟩ := exists_subsuperset_card_eq
    (subset_univ ({0,1} : Finset L)) (show ({0,1} : Finset L).card ≤ 2^s by
      simpa using hs₁) (show 2^s ≤ (univ : Finset L).card by simpa)
  have hJ : 2 ≤ (S.card : ℝ) := by exact_mod_cast hcard.symm ▸ hs₁
  have hqb : (Fintype.card L : ℝ) = B * S.card := by
    rw [hL,hcard]
    unfold B
    push_cast
    rfl
  have hsize : 2048 ≤ Fintype.card L := by
    rw [hL]
    exact le_trans (by omega : 2048 ≤ 2^d) (Nat.le_mul_of_pos_right _ (by positivity))
  have hd' : 16 * Fintype.card I * S.card ≤ Fintype.card L := by
    rw [hL,hcard]
    exact Nat.mul_le_mul_right _ (by omega)
  have hx' : x ≤ (S.card:ℝ) := by rw [hcard,Nat.cast_pow,Nat.cast_ofNat]; exact (le_max_left _ _).trans hs.le
  obtain ⟨henergy,hcost⟩ := hx S.card hx' hJ
  exact ⟨ProductSpace I L,inferInstance,inferInstance,inferInstance,
    scalar_seed hp' hv (hS (by simp)) (hS (by simp)) hJ hsize hd' hqb hcost henergy
      (product_cancels (by linarith) (by omega) hm hJ)⟩

/-- The fixed core exists unconditionally, with its binary space identified
with the additive group of a finite field. -/
theorem exists_core {r : ℕ} (hr : 2 ≤ r) (he : Even r)
    (hp : 2 * (r:ℝ) < p) (hq : p < 2 * (r:ℝ) + 2) :
    ∃ (Y : Type) (_ : Field Y) (_ : Algebra 𝔽 Y) (_ : Fintype Y),
      Nonempty (Core p Y) := by
  obtain ⟨X,_,_,_,⟨D⟩⟩ := exists_seed hr he hp hq
  let d := Module.finrank 𝔽 X
  have hd : d ≠ 0 := by
    intro hz
    have hn := D.size
    unfold d at hz
    rw [Module.card_eq_pow_finrank (K := 𝔽),hz,pow_zero] at hn
    norm_num at hn
  let Y := GaloisField 2 d
  let : Fintype Y := Fintype.ofFinite Y
  let e : X ≃ₗ[𝔽] Y := LinearEquiv.ofFinrankEq _ _ (GaloisField.finrank 2 hd).symm
  have h₂ : 2 ≤ (r:ℝ) := by exact_mod_cast hr
  exact ⟨Y,inferInstance,inferInstance,inferInstance,(D.reindex e).extend (by linarith)⟩

end Equilateral.Higher
