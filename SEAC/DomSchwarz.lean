import SEAC.DomAlgebra
import Mathlib.Analysis.Complex.BorelCaratheodory

/-!
# A Lipschitz estimate from real-part control on a complex ball
-/
noncomputable section
namespace SEAC.Dom
open Filter Topology Set EAC21 MvPolynomial
open scoped Classical BigOperators
variable {ι σ : Type} [Fintype ι] [Fintype σ]

open Metric

variable {c : Aff ι} {r M : ℝ}

/-- Apply Borel-Carathéodory on the complex line joining two points.
The chosen radii make the factor equal to at most `M / r`. -/
theorem scalar_lip (hr : 0 < r) (hM : 0 < M) {f : Aff ι → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball c (8*r)))
    (hb : ∀ v ∈ ball c (8*r), |(f v).re| ≤ M) {x y : Aff ι}
    (hx : x ∈ closedBall c r) (hy : y ∈ closedBall c r) :
    ‖f x - f y‖ ≤ (M / r) * ‖x - y‖ := by
  by_cases hxy : x = y
  · simp [hxy]
  let d := ‖x - y‖
  have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hd' : d ≤ 2*r := by
    have hdist := dist_triangle_right x y c
    unfold d
    rw [← dist_eq_norm]
    linarith [mem_closedBall.mp hx,mem_closedBall.mp hy]
  let u := (d : ℂ)⁻¹ • (x - y)
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hd.le]
    exact inv_mul_cancel₀ hd.ne'
  let l : ℂ → Aff ι := fun t => y + t • u
  have hl (t : ℂ) (ht : t ∈ ball 0 (6*r)) : l t ∈ ball c (8*r) := by
    have h1 : dist (l t) y = ‖t‖ := by
      rw [dist_eq_norm]
      simp only [l,add_sub_cancel_left,norm_smul,hu,mul_one]
    apply mem_ball.mpr
    apply (dist_triangle (l t) y c).trans_lt
    linarith [mem_ball_zero_iff.mp ht,mem_closedBall.mp hy]
  have hla (t : ℂ) : AnalyticAt ℂ l t := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  let g (t : ℂ) := f (l t) - f y
  have hg : DifferentiableOn ℂ g (ball 0 (6*r)) := fun t ht =>
    (((hf _ (hl t ht)).comp (hla t)).sub analyticAt_const).differentiableAt.differentiableWithinAt
  have hgre : MapsTo g (ball 0 (6*r)) {z | z.re ≤ 2*M} := by
    intro t ht
    change (f (l t) - f y).re ≤ 2*M
    rw [Complex.sub_re]
    have hy' : y ∈ ball c (8*r) := mem_ball.mpr (by linarith [mem_closedBall.mp hy])
    linarith [(abs_le.mp (hb _ (hl t ht))).2,(abs_le.mp (hb _ hy')).1]
  have hdmem : (d : ℂ) ∈ ball 0 (6*r) := by
    rw [mem_ball_zero_iff,Complex.norm_real,Real.norm_of_nonneg hd.le]
    linarith
  have h := Complex.borelCaratheodory_zero (by positivity) hg hgre (by positivity) hdmem
    (by simp [g,l])
  have hs : l d = x := by
    unfold l u
    rw [smul_smul,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hd.ne'),one_smul,add_sub_cancel]
  unfold g at h
  rw [hs,Complex.norm_real,Real.norm_of_nonneg hd.le] at h
  refine h.trans ?_
  change (2 * (2*M) * d) / (6*r - d) ≤ (M / r) * d
  rw [div_mul_eq_mul_div]
  apply (div_le_div_iff₀ (by linarith) hr).mpr
  nlinarith [mul_nonneg (mul_nonneg hM.le hd.le) (sub_nonneg.mpr hd')]

theorem vector_lip (hr : 0 < r) (hM : 0 < M) {L : Aff ι → Aff ι}
    (hL : AnalyticOnNhd ℂ L (ball c (8*r))) (hb : ∀ v ∈ ball c (8*r), ∀ i, |(L v i).re| ≤ M)
    {x y : Aff ι} (hx : x ∈ closedBall c r) (hy : y ∈ closedBall c r) :
    ‖L x - L y‖ ≤ (M / r) * ‖x - y‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  exact scalar_lip (f := fun t => L t i) hr hM
    (fun t ht => analyticAt_pi_iff.mp (hL t ht) i) (fun t ht => hb t ht i) hx hy

end SEAC.Dom
