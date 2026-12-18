import Equilateral.UpperInterpolation
import Equilateral.Dilation
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Dyadic copies of a finite interpolation set

The approximation on a scalar x has an error of order ε |x|^p plus
ε/n. This is the key to controlling the total diagonal error uniformly
in the ambient dimension.
-/
noncomputable section
open scoped Classical
open Finset
namespace Equilateral.Upper

theorem moment_dilate (a : ℝ) (μ : Atom) (k : ℕ) :
    moment k (dilate a μ) = a^k * moment k μ := by
  have h : (moment k).comp (dilate a) = a^k • moment k := by
    ext x
    change moment k (dilate a (dirac x)) = a^k * moment k (dirac x)
    rw [dilate_dirac, moment_dirac, moment_dirac, mul_pow]
  exact DFunLike.congr_fun h μ

theorem Vanishes.dilate {m : ℕ} {μ : Atom} (h : Vanishes m μ) (a : ℝ) :
    Vanishes m (Equilateral.dilate a μ) := by
  intro k hk
  rw [moment_dilate, h k hk, mul_zero]

/-- Number of doublings allowed before a coordinate is treated as negligible. -/
def depth (n : ℕ) := Nat.log 2 n + 1

private theorem shell {p x : ℝ} (hp : 1 ≤ p) {n : ℕ} (hn : 0 < n) (hx : |x| ≤ 1) :
    ∃ j : Fin (depth n+1), |x * (2:ℝ)^j.val| ≤ 1 ∧
      ((2:ℝ)^j.val)⁻¹ ^ p ≤ 2^p * |x|^p + (n:ℝ)⁻¹ := by
  let S := (range (depth n+1)).filter fun j ↦ |x| * (2:ℝ)^j ≤ 1
  have hS : S.Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega), by simpa using hx⟩⟩
  let j := S.max' hS
  obtain ⟨hj,hx'⟩ := mem_filter.mp (show j ∈ S from max'_mem _ _)
  have hj' := mem_range.mp hj
  refine ⟨⟨j,hj'⟩, ?_, ?_⟩
  · rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^j)]; exact hx'
  change ((2:ℝ)^j)⁻¹ ^ p ≤ _
  by_cases he : j = depth n
  · have hc : (n:ℝ) ≤ 2^j := by
      rw [he,depth]
      exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    exact (Real.rpow_le_self_of_le_one (by positivity)
        (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))) hp).trans
      (inv_anti₀ (by positivity) hc)
  · have he' : 1 < |x| * 2^(j+1) := by
      by_contra! hh
      have ha : j+1 ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega), hh⟩
      exact (Nat.lt_succ_self _).not_ge (le_max' S _ ha)
    rw [pow_succ] at he'
    have hf : ((2:ℝ)^j)⁻¹ ≤ 2 * |x| := by
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      linarith
    have hp' := zero_lt_one.trans_le hp
    have hh := Real.rpow_le_rpow (by positivity) hf hp'.le
    rw [Real.mul_rpow (by norm_num) (abs_nonneg _)] at hh
    exact hh.trans (le_add_of_nonneg_right (by positivity))

def accuracy (p : ℝ) : ℝ := 1 / (2 * (2^p + 1))

theorem accuracy_pos (p : ℝ) : 0 < accuracy p := by unfold accuracy; positivity

/-- A finite interpolation set per dyadic scale, for any positive tolerance. -/
theorem mesh_for {p ε : ℝ} (hp : 1 ≤ p) (m : ℕ) (hε : 0 < ε) :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      ∃ (I : Type) (_ : Fintype I) (y : I → ℝ),
        Fintype.card I ≤ (depth n + 1) * C ∧
        ∀ x : ℝ, |x| ≤ 1 → ∃ w : I → ℝ,
          let r := dirac x - ∑ i, w i • dirac (y i)
          Vanishes m r ∧ Q p r r ≤ ε * (2^p * |x|^p + (n:ℝ)⁻¹) := by
  have hp' := zero_lt_one.trans_le hp
  obtain ⟨J,_,z,hz⟩ := unit_mesh hp' m hε
  refine ⟨Fintype.card J + 1, Nat.succ_pos _, fun n hn ↦ ?_⟩
  let d (j : Fin (depth n+1)) := ((2:ℝ)^j.val)⁻¹
  let y (u : Fin (depth n+1) × J) := d u.1 * z u.2
  refine ⟨Fin (depth n+1) × J, inferInstance, y, ?_, ?_⟩
  · rw [Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_le_mul_left _ (Nat.le_succ _)
  intro x hx
  obtain ⟨j,hj,hscale⟩ := shell hp hn hx
  obtain ⟨w,hv,he⟩ := hz _ hj
  let r := dirac (x * (2:ℝ)^j.val) - ∑ i, w i • dirac (z i)
  let v (u : Fin (depth n+1) × J) := if u.1 = j then w u.2 else 0
  have h : dirac x - ∑ i, v i • dirac (y i) = dilate (d j) r := by
    have h₁ : d j * (x * (2:ℝ)^j.val) = x := by unfold d; field_simp
    rw [Fintype.sum_prod_type, sum_eq_single j]
    · simp only [r, map_sub, map_sum, map_smul, dilate_dirac, h₁, v, y, ite_true]
    · intro i _ hi
      simp [v,hi]
    · simp
  refine ⟨v, ?_⟩
  dsimp only
  rw [h]
  refine ⟨hv.dilate _, ?_⟩
  have hd : 0 < d j := by unfold d; positivity
  rw [Q_dilate_pos _ hd, mul_comm]
  exact mul_le_mul he hscale (by positivity) hε.le

/-- The tolerance that makes the trace at most half the number of points. -/
theorem mesh {p : ℝ} (hp : 1 ≤ p) (m : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      ∃ (I : Type) (_ : Fintype I) (y : I → ℝ),
        Fintype.card I ≤ (depth n + 1) * C ∧
        ∀ x : ℝ, |x| ≤ 1 → ∃ w : I → ℝ,
          let r := dirac x - ∑ i, w i • dirac (y i)
          Vanishes m r ∧ Q p r r ≤ accuracy p * (2^p * |x|^p + (n:ℝ)⁻¹) :=
  mesh_for hp m (accuracy_pos p)

end Equilateral.Upper
