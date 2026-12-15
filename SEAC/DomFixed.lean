import SEAC.DomSchwarz
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Uniform fixed points for a common logarithm branch
-/
noncomputable section
namespace SEAC.Dom
open Filter Topology Set EAC21 MvPolynomial
open scoped Classical BigOperators
variable {ι σ : Type} [Fintype ι] [Fintype σ]

open Metric
open scoped NNReal

variable {c u : Aff ι} {r M : ℝ} {L : Aff ι → Aff ι}

/-- The displacement and the derivative of the fixed point map are
controlled uniformly over all centers in the smaller ball. -/
theorem fixed_point (hr : 0 < r) (hM : 0 < M) (hsmall : 8*M ≤ r)
    (hL : AnalyticOnNhd ℂ L (ball c (8*r))) (hc : ‖L c‖ ≤ M)
    (hb : ∀ v ∈ ball c (8*r), ∀ i, |(L v i).re| ≤ M)
    (hu : dist u c ≤ r / 2) :
    ∃ z ∈ ball c r, u + L z = z ∧ ‖z - u‖ ≤ 2*M ∧ ‖fderiv ℂ L z‖ < 1 := by
  have hlip (x y : Aff ι) (hx : x ∈ closedBall c r) (hy : y ∈ closedBall c r) :
      ‖L x - L y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ :=
    (vector_lip hr hM hL hb hx hy).trans (mul_le_mul_of_nonneg_right
      ((div_le_iff₀ hr).mpr (by linarith)) (norm_nonneg _))
  have hB (x : Aff ι) (hx : x ∈ closedBall c r) : ‖L x‖ ≤ 2*M := by
    have h := vector_lip hr hM hL hb hx (mem_closedBall_self hr.le)
    have h' : ‖x - c‖ ≤ r := by rw [← dist_eq_norm]; exact hx
    have hs := h.trans (mul_le_mul_of_nonneg_left h' (div_nonneg hM.le hr.le))
    rw [div_mul_cancel₀ _ hr.ne'] at hs
    linarith [norm_le_norm_sub_add (L x) (L c)]
  let g (x : Aff ι) := u + L x
  have ht (x : Aff ι) (hx : x ∈ closedBall c r) : dist (g x) c < r := by
    have hd : dist (g x) u = ‖L x‖ := by rw [dist_eq_norm]; simp [g]
    linarith [dist_triangle (g x) u c,hB x hx]
  let K : ℝ≥0 := ⟨1/2,by norm_num⟩
  have hm : MapsTo g (closedBall c r) (closedBall c r) :=
    fun x hx => mem_closedBall.mpr (ht x hx).le
  have hcon : ContractingWith K (hm.restrict _ _ _) := by
    refine ⟨show (1/2 : ℝ) < 1 by norm_num,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    change dist (g x.val) (g y.val) ≤ (1 / 2 : ℝ) * dist x.val y.val
    rw [dist_eq_norm,dist_eq_norm]
    simp only [g,add_sub_add_left_eq_sub]
    exact hlip _ _ x.property y.property
  obtain ⟨z,hz,he,_⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete
    hm hcon (mem_closedBall_self hr.le) (edist_ne_top _ _)
  have hfix : u + L z = z := he
  have hz' : z ∈ ball c r := mem_ball.mpr (by simpa only [he.eq] using ht z hz)
  refine ⟨z,hz',hfix,?_,?_⟩
  · rw [← eq_sub_iff_add_eq'.mpr hfix]
    exact hB z hz
  · apply lt_of_le_of_lt (b := (1/2 : ℝ)) _ (by norm_num)
    refine norm_fderiv_le_of_lip' ℂ (by norm_num) ?_
    filter_upwards [isOpen_ball.mem_nhds hz'] with x hx
    exact hlip x z (ball_subset_closedBall hx) hz

end SEAC.Dom
