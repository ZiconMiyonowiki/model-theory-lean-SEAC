import SEAC.HeightBound
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-!
# Inputs from a nonzero integral polynomial

The reciprocal polynomial handles the inverse root, including the case
of vanishing constant coefficient.
-/

noncomputable section
namespace SEAC.Height
open Set Polynomial NumberField _root_.Height
open scoped Classical IntermediateField

open scoped NNReal

variable {x y : ℂ} {p : ℤ[X]} {B : ℝ}

theorem root_degree (hp : p ≠ 0) (hx : aeval x p = 0) :
    IsAlgebraic ℚ x ∧ (minpoly ℚ x).natDegree ≤ p.natDegree := by
  have hm : p.map (algebraMap ℤ ℚ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (FaithfulSMul.algebraMap_injective ℤ ℚ)).mpr hp
  have he : aeval x (p.map (algebraMap ℤ ℚ)) = 0 := by
    rwa [aeval_map_algebraMap]
  exact ⟨⟨_,hm,he⟩,(natDegree_le_of_dvd (minpoly.dvd ℚ x he) hm).trans natDegree_map_le⟩

theorem conjugate_root (hx : aeval x p = 0) (hy : IsConjRoot ℚ x y) :
    aeval y p = 0 := by
  have he : aeval x (p.map (algebraMap ℤ ℚ)) = 0 := by
    rwa [aeval_map_algebraMap]
  obtain ⟨q,hq⟩ := minpoly.dvd ℚ x he
  rw [← aeval_map_algebraMap ℚ, hq, map_mul, hy.aeval_eq_zero, zero_mul]

theorem root_bound (hp : p ≠ 0) (hb : ∀ i, |(p.coeff i : ℝ)| ≤ B)
    (hx : aeval x p = 0) : ‖x‖ ≤ B + 1 := by
  have hf := FaithfulSMul.algebraMap_injective ℤ ℂ
  let q : ℂ[X] := p.map (algebraMap ℤ ℂ)
  have hq : q ≠ 0 := (Polynomial.map_ne_zero_iff hf).mpr hp
  have hr : q.IsRoot x := by
    dsimp only [q]
    rw [IsRoot.def, eval_map]
    exact hx
  have hB : 0 ≤ B := (abs_nonneg _).trans (hb 0)
  have hsup : (Finset.range q.natDegree).sup (fun i => ‖q.coeff i‖₊) ≤ B.toNNReal := by
    apply Finset.sup_le
    intro i _
    change ‖(p.map (algebraMap ℤ ℂ)).coeff i‖₊ ≤ _
    rw [← NNReal.coe_le_coe, coe_nnNorm, coeff_map, eq_intCast, Complex.norm_intCast,
      Real.coe_toNNReal _ hB]
    exact hb i
  have hlead : (1 : ℝ≥0) ≤ ‖q.leadingCoeff‖₊ := by
    dsimp only [q]
    rw [← NNReal.coe_le_coe, NNReal.coe_one, coe_nnNorm, leadingCoeff_map_of_injective hf,
      eq_intCast, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.mpr hp)
  have hc : cauchyBound q ≤ B.toNNReal + 1 := by
    rw [cauchyBound]
    exact add_le_add_left ((div_le_self (by positivity) hlead).trans hsup) _
  have ht := NNReal.coe_le_coe.mpr ((IsRoot.norm_lt_cauchyBound hq hr).le.trans hc)
  rwa [coe_nnNorm, NNReal.coe_add, NNReal.coe_one, Real.coe_toNNReal _ hB] at ht

theorem root_integral (hx : aeval x p = 0) :
    IsIntegral ℤ ((p.leadingCoeff.natAbs : ℂ) * x) := by
  have h := isIntegral_leadingCoeff_smul p x hx
  rw [zsmul_eq_mul] at h
  rcases Int.natAbs_eq p.leadingCoeff with h1|h1
  · rw [h1, Int.cast_natCast] at h
    exact h
  · rw [h1, Int.cast_neg, Int.cast_natCast, neg_mul] at h
    simpa only [neg_neg] using h.neg

theorem root_controlled (hp : p ≠ 0) (hb : ∀ i, |(p.coeff i : ℝ)| ≤ B)
    (hx : aeval x p = 0) : Controlled (B + 1) x := by
  refine ⟨⟨_, Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr hp), ?_, root_integral hx⟩,
    fun _ hy => root_bound hp hb (conjugate_root hx hy)⟩
  have h : |(p.leadingCoeff : ℝ)| ≤ B := hb _
  have ht : (p.leadingCoeff.natAbs : ℝ) = |(p.leadingCoeff : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  rw [ht]
  exact h.trans (le_add_of_nonneg_right zero_le_one)

theorem reciprocal_root (hx : aeval x p = 0) (hx0 : x ≠ 0) :
    aeval x⁻¹ p.reverse = 0 := by
  let := invertibleOfNonzero hx0
  have ht := (eval₂_reverse_eq_zero_iff (algebraMap ℤ ℂ) x p).mpr hx
  rwa [invOf_eq_inv, ← aeval_def] at ht

theorem root_inv_controlled (hp : p ≠ 0) (hb : ∀ i, |(p.coeff i : ℝ)| ≤ B)
    (hx : aeval x p = 0) (hx0 : x ≠ 0) : Controlled (B + 1) x⁻¹ := by
  apply root_controlled (mt reverse_eq_zero.mp hp) _ (reciprocal_root hx hx0)
  intro i
  rw [coeff_reverse]
  exact hb _

end SEAC.Height
