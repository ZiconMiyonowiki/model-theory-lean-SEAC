import SEAC.Slow

/-!
# Polylogarithmic estimates imply subpolynomial growth
-/

noncomputable section
namespace SEAC
open Filter Real

def logSize (n : ℕ) := ⌈Real.log ((n : ℝ) + 2)⌉₊

theorem logSize_slow : Slow logSize := by
  intro k
  have hl := isLittleO_log_rpow_rpow_atTop (k : ℝ) (show (0 : ℝ) < 1 by norm_num)
  have hu := hl.bound (show 0 < (2 : ℝ)⁻¹ / 2^k by positivity)
  have ht : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
    tendsto_atTop_mono (fun _ => by simp) tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually hu,ht.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 1),
    ht.eventually_ge_atTop (4 : ℝ)] with n h hlog hn
  have hp : 0 ≤ (n : ℝ) + 2 := by positivity
  have h0 : 0 ≤ Real.log ((n : ℝ) + 2) := zero_le_one.trans hlog
  simp only [Real.rpow_natCast,Real.rpow_one,Real.norm_of_nonneg hp,
    Real.norm_of_nonneg (pow_nonneg h0 k)] at h
  have he : (logSize n : ℝ) ≤ 2 * Real.log ((n : ℝ) + 2) := by
    unfold logSize
    exact (Nat.ceil_lt_add_one h0).le.trans (by linarith)
  have hq : 2 ^ k * (Real.log ((n : ℝ) + 2)) ^ k ≤ (2 : ℝ)⁻¹ * (n + 2) := by
    apply le_trans (mul_le_mul_of_nonneg_left h (show 0 ≤ (2 : ℝ)^k by positivity))
    rw [← mul_assoc,mul_div_cancel₀ _ (show (2 : ℝ)^k ≠ 0 by positivity)]
  have hx : (logSize n : ℝ) ^ k ≤ (n : ℝ) := by
    apply le_trans (pow_le_pow_left₀ (Nat.cast_nonneg _) he k)
    rw [mul_pow]
    exact hq.trans (by linarith)
  exact_mod_cast hx

theorem logSize_bound (n : ℕ) : Real.log ((n : ℝ) + 2) ≤ (logSize n : ℝ) :=
  Nat.le_ceil _

def polylog (k n : ℕ) : ℕ := k * (1 + logSize n)^k

theorem polylog_slow (k : ℕ) : Slow (polylog k) :=
  (Slow.const k).mul (((Slow.const 1).add logSize_slow).pow k)

theorem polylog_bound (k n : ℕ) :
    (k : ℝ) * (1 + Real.log ((n : ℝ) + 2)) ^ k ≤ polylog k n := by
  unfold polylog
  push_cast
  have hl : 0 ≤ Real.log ((n : ℝ) + 2) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
  gcongr
  exact logSize_bound n

end SEAC
