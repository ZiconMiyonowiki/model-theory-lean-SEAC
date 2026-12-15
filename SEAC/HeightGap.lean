import SEAC.HeightBound

/-!
# Radical control up to roots of unity

All constants depend exclusively on the bound on the degree of the radical.
-/

noncomputable section
namespace SEAC.Height
open Set Polynomial NumberField _root_.Height
open scoped Classical IntermediateField


variable {ι : Type*} [Fintype ι] {H : ℝ}

theorem relation_height (g : ι → ℂ) (r : ι → ℤ) (w ζ : ℂ) (m : ℕ)
    (hg : ∀ i, Controlled H (g i)) (hi : ∀ i, Controlled H (g i)⁻¹)
    (hw : IsAlgebraic ℚ w) (hz : ∃ n : ℕ, 0 < n ∧ ζ ^ n = 1)
    (he : w ^ m = ζ * ∏ i, g i ^ r i) :
    (m : ℝ) * absLogHeight₁ w ≤ 3 * ((∑ i, (r i).natAbs : ℕ) : ℝ) * Real.log H := by
  have h := abs_power_of_controlled hw (controlled_relation g r hg hi hz he)
  rwa [Real.log_pow, ← mul_assoc] at h

def radicalGap (D : ℕ) : ℝ := absoluteGap D / 3

theorem radicalGap_pos (D : ℕ) : 0 < radicalGap D :=
  div_pos (absoluteGap_pos D) (by norm_num)

theorem gap_exact {D : ℕ} (g : ι → ℂ) (r : ι → ℤ) (w ζ : ℂ) (m : ℕ)
    (hg : ∀ i, Controlled H (g i)) (hi : ∀ i, Controlled H (g i)⁻¹)
    (hw0 : w ≠ 0) (hw : IsAlgebraic ℚ w) (hd : (minpoly ℚ w).natDegree ≤ D)
    (hz : ∃ n : ℕ, 0 < n ∧ ζ ^ n = 1) (hm : 0 < m)
    (he : w ^ m = ζ * ∏ i, g i ^ r i)
    (hs : Real.log H * ((∑ i, (r i).natAbs : ℕ) : ℝ) < radicalGap D * m) :
    w ^ rootExponent D = 1 := by
  apply absolute_small hw0 hw hd
  apply (mul_lt_mul_iff_right₀ (by exact_mod_cast hm : (0 : ℝ) < m)).mp
  have h := relation_height g r w ζ m hg hi hw hz he
  unfold radicalGap at hs
  linarith

theorem gap (D : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ L : ℕ, 0 < L ∧ ∀ {ι : Type*} [Fintype ι] {H : ℝ},
      1 ≤ H → ∀ (g : ι → ℂ) (r : ι → ℤ) (w ζ : ℂ) (m : ℕ),
      (∀ i, Controlled H (g i)) → (∀ i, Controlled H (g i)⁻¹) →
      w ≠ 0 → IsAlgebraic ℚ w → (minpoly ℚ w).natDegree ≤ D →
      (∃ n : ℕ, 0 < n ∧ ζ ^ n = 1) → 0 < m → w ^ m = ζ * ∏ i, g i ^ r i →
      (Real.log H + 1) * ((∑ i, (r i).natAbs : ℕ) : ℝ) < ε * m →
      w ^ L = 1 := by
  refine ⟨radicalGap D, radicalGap_pos D, rootExponent D, rootExponent_pos D, ?_⟩
  intro ι _ H _ g r w ζ m hg hi hw0 hw hd hz hm he hs
  apply gap_exact g r w ζ m hg hi hw0 hw hd hz hm he
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (Nat.cast_nonneg _)) hs

end SEAC.Height
