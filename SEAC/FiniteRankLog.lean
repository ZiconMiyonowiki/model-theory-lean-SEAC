import SEAC.SlowLog

/-!
# Removing a logarithm of the unknown height

A tangent inequality gives a linear bound on the full matrix norm and
retains a logarithmic bound for the nonperiodic part, including small radii.
-/

noncomputable section
namespace SEAC.FiniteRank

theorem absorb {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ H R : ℝ, 0 ≤ H → 0 ≤ R →
      H ≤ d * R + c * (1 + Real.log (H+2)) → H+2 ≤ A * (R+2) := by
  let s := 2*c+2
  have hs : 1 ≤ s := by dsimp [s]; linarith
  have hs' : 0 < s := by linarith
  have hl := Real.log_nonneg hs
  have hp := mul_nonneg hc hl
  refine ⟨2*d + (2*c*Real.log s + 4), by linarith, fun H R hH hR hh => ?_⟩
  have hx : 0 < H + 2 := by linarith
  have ht := Real.log_le_sub_one_of_pos (div_pos hx hs')
  rw [Real.log_div hx.ne' hs'.ne'] at ht
  have hu : 2*c * ((H+2)/s) ≤ H+2 := by
    calc
      _ ≤ s * ((H+2)/s) :=
        mul_le_mul_of_nonneg_right (by dsimp [s]; linarith) (div_pos hx hs').le
      _ = _ := mul_div_cancel₀ _ hs'.ne'
  have hv := mul_le_mul_of_nonneg_left ht hc
  have hw : 0 ≤ (2*c*Real.log s + 4) * R := mul_nonneg (by linarith) hR
  linarith

theorem logarithm_bound {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) :
    ∃ B : ℕ, ∀ (H : ℝ) (R : ℕ), 0 ≤ H → H ≤ d * R + c * (1 + Real.log (H+2)) →
      c * (1 + Real.log (H+2)) ≤ (↑(B * (1 + logSize R)) : ℝ) := by
  obtain ⟨A,hA,h⟩ := absorb hc hd
  have hl := Real.log_nonneg hA
  refine ⟨⌈c * (1 + Real.log A)⌉₊,fun H R hH hh => ?_⟩
  have hr := h H R hH (Nat.cast_nonneg R) hh
  have ht := Real.log_le_log (by linarith : 0 < H+2) hr
  rw [Real.log_mul (by linarith : A ≠ 0) (by positivity)] at ht
  push_cast
  calc
    _ ≤ c * ((1 + Real.log A) * (1 + (logSize R : ℝ))) := by
      apply mul_le_mul_of_nonneg_left _ hc
      linarith [logSize_bound R,mul_nonneg hl (Nat.cast_nonneg (α := ℝ) (logSize R))]
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)

end SEAC.FiniteRank
