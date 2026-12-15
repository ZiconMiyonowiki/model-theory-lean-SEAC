import SEAC.DomAlgebra
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# A cone of large balls avoiding a prescribed polynomial
-/
noncomputable section
namespace SEAC.Dom
open Filter Topology Set EAC21 MvPolynomial
open scoped Classical BigOperators
variable {ι σ : Type} [Fintype ι] [Fintype σ]

open Metric

def period : ℂ := 2 * Real.pi * Complex.I

theorem period_ne : period ≠ 0 := by
  unfold period
  exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

def periods (k : ι → ℤ) : Aff ι := fun i => (k i : ℂ) * period

omit [Fintype ι] in
theorem periods_injective : Function.Injective (periods (ι := ι)) := by
  intro k l he
  funext i
  exact_mod_cast mul_right_cancel₀ period_ne (congrFun he i)

omit [Fintype ι] in
theorem periods_exp (k : ι → ℤ) (i : ι) : Complex.exp (periods k i) = 1 :=
  Complex.exp_int_mul_two_pi_mul_I (k i)

omit [Fintype ι] in
theorem grid_nonzero {A : MvPolynomial ι ℂ} (ha : A ≠ 0) :
    ∃ k : ι → ℤ, eval (periods k) A ≠ 0 := by
  let f : ℤ → ℂ := fun t => (t : ℂ) * period
  have hf : Function.Injective f := by
    intro s t h
    exact_mod_cast mul_right_cancel₀ period_ne h
  by_contra! hn
  apply ha
  apply MvPolynomial.funext_set (fun _ => range f) (fun _ => Set.infinite_range_of_injective hf)
  intro x hx
  choose k hk using fun i => hx i (mem_univ i)
  have he : periods k = x := funext hk
  rw [← he,hn,map_zero]

omit [Fintype ι] in
theorem top_nonzero {A : MvPolynomial ι ℂ} (ha : A ≠ 0) :
    homogeneousComponent A.totalDegree A ≠ 0 := by
  obtain ⟨m,hm,hmax⟩ := Finset.exists_mem_eq_sup A.support (support_nonempty.mpr ha)
    (fun s => s.sum fun _ e => e)
  have he : m.degree = A.totalDegree := hmax.symm
  intro h
  have hc := coeff_homogeneousComponent A.totalDegree A m
  simp only [h,ite_eq_left he] at hc
  change 0 = A.coeff m at hc
  exact mem_support_iff.mp hm hc.symm

/-- The homogenization is written as a finite sum to keep the scaling
parameter real, while the coordinates have their complex norm. -/
def normalized (A : MvPolynomial ι ℂ) (p : ℝ × Aff ι) : ℂ :=
  ∑ j ∈ Finset.range (A.totalDegree + 1),
    (p.1 : ℂ) ^ (A.totalDegree - j) * eval p.2 (homogeneousComponent j A)

omit [Fintype ι] in
theorem normalized_zero (A : MvPolynomial ι ℂ) (x : Aff ι) :
    normalized A (0,x) = eval x (homogeneousComponent A.totalDegree A) := by
  unfold normalized
  rw [Finset.sum_range_succ]
  have h : ∀ j ∈ Finset.range A.totalDegree, ((0 : ℝ) : ℂ) ^ (A.totalDegree - j) *
      eval x (homogeneousComponent j A) = 0 := by
    intro j hj
    rw [Complex.ofReal_zero,zero_pow (Nat.sub_pos_of_lt (Finset.mem_range.mp hj)).ne',zero_mul]
  rw [Finset.sum_eq_zero h,zero_add,Nat.sub_self,pow_zero,one_mul]

omit [Fintype ι] in
theorem normalized_scale (A : MvPolynomial ι ℂ) (x : Aff ι) (t : ℝ) :
    normalized A (t,(t : ℂ) • x) = (t : ℂ) ^ A.totalDegree * eval x A := by
  have he := congrArg (eval x) (sum_homogeneousComponent A)
  rw [map_sum] at he
  unfold normalized
  rw [← he,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  dsimp only
  rw [(homogeneousComponent_isHomogeneous j A).eval_smul,← mul_assoc,← pow_add,
    Nat.sub_add_cancel (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]

theorem normalized_continuous (A : MvPolynomial ι ℂ) : Continuous (normalized A) := by
  apply continuous_finsetSum
  intro j _
  exact ((Complex.continuous_ofReal.comp continuous_fst).pow _).mul
    ((continuous_iff_continuousAt.mpr fun x => (analyticAt_eval_base
      (homogeneousComponent j A) x).continuousAt).comp continuous_snd)


/-- Linear-size balls in a fixed integral period direction stay off the
bad hypersurface. Quadratic scale absorbs fixed constants in the norm bounds. -/
theorem large_balls_at {A : MvPolynomial ι ℂ} {k : ι → ℤ}
    (hk : eval (periods k) (homogeneousComponent A.totalDegree A) ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ r : ℝ in atTop,
      ∀ x ∈ ball ((r : ℂ) • periods k) (c * r),
        ‖x‖ ≤ r ^ 2 ∧ eval x A ≠ 0 ∧ ‖(eval x A)⁻¹‖ ≤ r ^ 2 := by
  let v := periods k
  let b := ‖normalized A (0,v)‖ / 2
  have hb : 0 < b := by
    unfold b
    rw [normalized_zero]
    exact half_pos (norm_pos_iff.mpr hk)
  have he : ∀ᶠ p in 𝓝 ((0 : ℝ),v), b < ‖normalized A p‖ :=
    (normalized_continuous A).norm.continuousAt.eventually
      (lt_mem_nhds (by change b < ‖normalized A (0,v)‖; unfold b at *; linarith))
  obtain ⟨c,hc,h⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨c,hc,?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ),eventually_ge_atTop (c + ‖v‖),
    eventually_ge_atTop b⁻¹, (tendsto_inv_atTop_zero.eventually (Iio_mem_nhds hc))]
    with r hr hrv hrb hrc
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hri := inv_pos.mpr hr0
  have hr2 : r ≤ r ^ 2 := by nlinarith
  intro x hx
  change dist x ((r : ℂ) • v) < c * r at hx
  have hnorm : ‖x‖ ≤ r ^ 2 := by
    calc
      _ ≤ dist x ((r : ℂ) • v) + ‖(r : ℂ) • v‖ := by
        rw [dist_eq_norm]
        exact norm_le_norm_sub_add _ _
      _ ≤ c * r + r * ‖v‖ := by
        rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hr0.le]
        exact add_le_add hx.le le_rfl
      _ = (c + ‖v‖) * r := by ring
      _ ≤ _ := by rw [sq]; exact mul_le_mul_of_nonneg_right hrv hr0.le
  have hu : dist ((r⁻¹ : ℝ),((r⁻¹ : ℝ) : ℂ) • x) (0,v) < c := by
    rw [Prod.dist_eq,max_lt_iff,dist_zero_right,Real.norm_of_nonneg hri.le]
    refine ⟨hrc,?_⟩
    have hv : ((r⁻¹ : ℝ) : ℂ) • ((r : ℂ) • v) = v := by
      rw [smul_smul,← Complex.ofReal_mul,inv_mul_cancel₀ hr0.ne',Complex.ofReal_one,one_smul]
    rw [dist_eq_norm,← hv,← smul_sub,norm_smul,Complex.norm_real,Real.norm_of_nonneg hri.le]
    rw [dist_eq_norm] at hx
    exact (inv_mul_lt_iff₀ hr0).mpr (by rw [mul_comm]; exact hx)
  have hlow := h hu
  rw [normalized_scale,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hri.le] at hlow
  have hbe : b < ‖eval x A‖ := hlow.trans_le (mul_le_of_le_one_left (norm_nonneg _)
    (pow_le_one₀ hri.le (inv_le_one_of_one_le₀ hr)))
  refine ⟨hnorm,norm_pos_iff.mp (hb.trans hbe),?_⟩
  rw [norm_inv]
  exact (inv_anti₀ hb hbe.le).trans (hrb.trans hr2)


theorem large_balls {A : MvPolynomial ι ℂ} (ha : A ≠ 0) :
    ∃ (k : ι → ℤ) (c : ℝ), 0 < c ∧ ∀ᶠ r : ℝ in atTop,
      ∀ x ∈ ball ((r : ℂ) • periods k) (c * r),
        ‖x‖ ≤ r ^ 2 ∧ eval x A ≠ 0 ∧ ‖(eval x A)⁻¹‖ ≤ r ^ 2 := by
  obtain ⟨k,hk⟩ := grid_nonzero (top_nonzero ha)
  exact ⟨k,large_balls_at hk⟩

end SEAC.Dom
