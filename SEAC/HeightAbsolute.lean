import SEAC.HeightUniform

/-!
# A uniform gap for absolute logarithmic height

The normalization uses the degree of the individual element. It is
therefore valid even when the ambient fields change.
-/

noncomputable section
namespace SEAC.Height
open Set Polynomial NumberField _root_.Height
open scoped Classical IntermediateField

open IntermediateField

def absoluteGap (D : ℕ) : ℝ := fieldGap D / (D + 1 : ℝ)

theorem absoluteGap_pos (D : ℕ) : 0 < absoluteGap D :=
  div_pos (fieldGap_pos D) (by positivity)

variable {E : Type*} [Field E] [CharZero E]

theorem abs_log_formula {x : E} (hx : IsAlgebraic ℚ x) [NumberField ℚ⟮x⟯] :
    absLogHeight₁ x * Module.finrank ℚ ℚ⟮x⟯ = logHeight₁ (AdjoinSimple.gen ℚ x) := by
  have hd : (Module.finrank ℚ ℚ⟮x⟯ : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := ℚ⟮x⟯)).ne'
  rw [absLogHeight₁, absMulHeight₁, dite_eq_left hx.isIntegral, Real.log_rpow (mulHeight₁_pos _)]
  rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hd, one_mul]
  rfl

theorem absolute_nonneg {x : E} (hx : IsAlgebraic ℚ x) : 0 ≤ absLogHeight₁ x := by
  have : FiniteDimensional ℚ ℚ⟮x⟯ := adjoin.finiteDimensional hx.isIntegral
  have : NumberField ℚ⟮x⟯ := {}
  have hd : (0 : ℝ) < Module.finrank ℚ ℚ⟮x⟯ := by exact_mod_cast Module.finrank_pos
  apply nonneg_of_mul_nonneg_left _ hd
  rw [abs_log_formula hx]
  exact zero_le_logHeight₁ _

theorem absolute_small {D : ℕ} {x : E} (hx : x ≠ 0) (halg : IsAlgebraic ℚ x)
    (hd : (minpoly ℚ x).natDegree ≤ D) (h : absLogHeight₁ x < absoluteGap D) :
    x ^ rootExponent D = 1 := by
  have : FiniteDimensional ℚ ℚ⟮x⟯ := adjoin.finiteDimensional halg.isIntegral
  have : NumberField ℚ⟮x⟯ := {}
  have hd' : Module.finrank ℚ ℚ⟮x⟯ ≤ D := (adjoin.finrank halg.isIntegral).le.trans hd
  have hs : logHeight₁ (AdjoinSimple.gen ℚ x) < fieldGap D := by
    rw [← abs_log_formula halg]
    have hD : (Module.finrank ℚ ℚ⟮x⟯ : ℝ) ≤ D := by exact_mod_cast hd'
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (hD.trans (le_add_of_nonneg_right zero_le_one)) (absolute_nonneg halg))
      ((lt_div_iff₀ (by positivity : 0 < (D : ℝ) + 1)).mp h)
  have hn : AdjoinSimple.gen ℚ x ≠ 0 := fun he => hx (congrArg Subtype.val he)
  have ht := field_small hd' hn hs
  simpa only [map_pow, map_one, AdjoinSimple.algebraMap_gen] using
    congrArg (algebraMap ℚ⟮x⟯ E) ht

theorem absolute_gap {D : ℕ} {x : E} (hx : x ≠ 0) (halg : IsAlgebraic ℚ x)
    (hd : (minpoly ℚ x).natDegree ≤ D) (h : x ^ rootExponent D ≠ 1) :
    absoluteGap D ≤ absLogHeight₁ x :=
  le_of_not_gt (fun hl => h (absolute_small hx halg hd hl))

theorem height_zero_of_torsion {x : E} (halg : IsAlgebraic ℚ x)
    {n : ℕ} (hn : 0 < n) (he : x ^ n = 1) : absLogHeight₁ x = 0 := by
  have : FiniteDimensional ℚ ℚ⟮x⟯ := adjoin.finiteDimensional halg.isIntegral
  have : NumberField ℚ⟮x⟯ := {}
  have ht : AdjoinSimple.gen ℚ x ^ n = 1 := by
    apply Subtype.ext
    exact he
  have hs := logHeight₁_pow (AdjoinSimple.gen ℚ x) n
  rw [ht, logHeight₁_one, ← abs_log_formula halg] at hs
  have hd : (Module.finrank ℚ ℚ⟮x⟯ : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := ℚ⟮x⟯)).ne'
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hs.symm).resolve_left
    (by exact_mod_cast hn.ne'))).resolve_right hd

end SEAC.Height
