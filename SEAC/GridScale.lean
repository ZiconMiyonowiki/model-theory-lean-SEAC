import SEAC.GridRescale

/-!
# Separating the periods and the perturbation

Side m, spacing m^(d+3), and distance m^(d+5) give a polynomial
bound on the final solution and a normalized error at most m^(-d-1).
-/

noncomputable section
namespace SEAC.Grid
open Filter EAC21
open scoped Topology

theorem power_test {m B : ℝ} {d : ℕ} (hm : 1 ≤ m) (hb : 0 ≤ B)
    (ht : B * 2^d < m) : B * (m+1)^d * (m^(d+1))⁻¹ < 1 := by
  have hm' : 0 < m := zero_lt_one.trans_le hm
  apply (mul_inv_lt_iff₀ (by positivity : 0 < m^(d+1))).mpr
  calc
    _ ≤ B * (2*m)^d := by gcongr; linarith
    _ = B * 2^d * m^d := by rw [mul_pow,mul_assoc]
    _ < m * m^d := mul_lt_mul_of_pos_right ht (by positivity)
    _ = 1 * m^(d+1) := by rw [pow_succ',one_mul]

theorem power_space {m δ : ℝ} (d : ℕ) (hm : 0 ≤ m)
    (ht : ‖Dom.period‖ ≤ δ * m) :
    m^(d+3) * ‖Dom.period‖ * m ≤ δ * m^(d+5) := by
  calc
    _ ≤ m^(d+3) * (δ * m) * m := by gcongr
    _ = _ := by ring

def loss (D n : ℕ) := (2 : ℝ) * (D * (n : ℝ) + Real.pi)

theorem log_cost {m : ℝ} (D n : ℕ) (hm : 1 ≤ m) :
    2 * Dom.logBound D (m^n) ≤ loss D n * m := by
  have hm' := zero_lt_one.trans_le hm
  rw [Dom.logBound,Real.log_pow,loss]
  have hl : Real.log m ≤ m := (Real.log_le_sub_one_of_pos hm').trans (sub_le_self _ zero_le_one)
  calc
    _ ≤ 2 * (D * ((n : ℝ) * m) + Real.pi * m) := by
      gcongr
      exact le_mul_of_one_le_right Real.pi_pos.le hm
    _ = _ := by ring

theorem power_error {m : ℝ} (D d : ℕ) (hm : 1 ≤ m)
    (ht : loss D (d+5) ≤ ‖Dom.period‖ * m) :
    2 * Dom.logBound D (m^(d+5)) ≤ (m^(d+1))⁻¹ * (m^(d+3) * ‖Dom.period‖) := by
  have hm' := zero_lt_one.trans_le hm
  calc
    _ ≤ loss D (d+5) * m := log_cost D (d+5) hm
    _ ≤ ‖Dom.period‖ * m * m := by gcongr
    _ = _ := by
      rw [inv_mul_eq_div,eq_div_iff (by positivity : m^(d+1) ≠ 0)]
      ring

theorem trial_norm {ι : Type} [Fintype ι] (D d : ℕ) {m δ : ℝ} {c y z : Aff ι}
    (hm : 1 ≤ m) (ht : loss D (d+5) + δ + ‖c‖ ≤ m)
    (hy : dist y (Dom.ray c (m^(d+5))) ≤ δ * m^(d+5))
    (hz : ‖z-y‖ ≤ 2 * Dom.logBound D (m^(d+5))) :
    ‖z‖ ≤ m^(d+6) := by
  have hm' := zero_lt_one.trans_le hm
  have hl : 0 ≤ loss D (d+5) := by unfold loss; positivity
  have hr : m ≤ m^(d+5) := le_self_pow₀ hm (by omega)
  have hy' : ‖y‖ ≤ δ * m^(d+5) + m^(d+5) * ‖c‖ := by
    have h := norm_add_le (y-Dom.ray c (m^(d+5))) (Dom.ray c (m^(d+5)))
    rw [sub_add_cancel,← dist_eq_norm,Dom.ray_norm _ (by positivity)] at h
    exact h.trans (add_le_add hy le_rfl)
  have h := norm_add_le (z-y) y
  rw [sub_add_cancel] at h
  calc
    _ ≤ loss D (d+5) * m^(d+5) + (δ * m^(d+5) + m^(d+5) * ‖c‖) :=
      h.trans (add_le_add ((hz.trans (log_cost D (d+5) hm)).trans
        (mul_le_mul_of_nonneg_left hr hl)) hy')
    _ = (loss D (d+5) + δ + ‖c‖) * m^(d+5) := by ring
    _ ≤ m * m^(d+5) := mul_le_mul_of_nonneg_right ht (by positivity)
    _ = _ := by rw [pow_succ' m (d+5)]

end SEAC.Grid
