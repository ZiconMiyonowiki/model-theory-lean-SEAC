import SEAC.DomDirection
import SEAC.DomLog
import SEAC.DomFixed
import SEAC.DomTransverse

/-!
# Actual transverse exponential points near every period in a large cone
-/
noncomputable section
namespace SEAC.Dom
open Filter Topology Set EAC21 MvPolynomial
open scoped Classical BigOperators
variable {ι σ : Type} [Fintype ι] [Fintype σ]

open Metric

variable {V : Set (Ambient ι)} {P : AmbientPoly ι} {a : Aff ι}
variable {r R : ℝ} {c : Aff ι} {d : ℕ}

def logBound (d : ℕ) (R : ℝ) := d * Real.log R + Real.pi

theorem logBound_pos (d : ℕ) (hR : 1 ≤ R) : 0 < logBound d R :=
  add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hR)) Real.pi_pos

/-- A sheet of the inverse of `id - L` on the chosen periods. Sharing one
logarithm across the sheet gives injectivity, independent of the displacement. -/
def Sheet (V : Set (Ambient ι)) (a : Aff ι) (P : AmbientPoly ι) (c : Aff ι) (r M : ℝ)
    (L : Aff ι → Aff ι) : Prop :=
  AnalyticOnNhd ℂ L (ball c (8*r)) ∧
  (∀ x ∈ closedBall c r, ∀ y ∈ closedBall c r, ‖L x - L y‖ ≤ M/r * ‖x - y‖) ∧
  ∀ j : ι → ℤ, dist (periods j) c ≤ r/2 →
    ∃ z ∈ ball c r, periods j + L z = z ∧ ‖z - periods j‖ ≤ 2*M ∧
      RelativeTransverse univ V (expMap a) z ∧ polyAt P (graph (expMap a) z) ≠ 0

theorem solve_on_ball_with (ha : a ∈ torus ι) (hr : 0 < r) {M : ℝ} (hM : 0 < M)
    (hs : 8 * M ≤ r) {B : ℝ} {f L : Aff ι → Aff ι}
    (hf : Branch V a P (ball c (8*r)) B f)
    (hL : AnalyticOnNhd ℂ L (ball c (8*r))) (hc : ‖L c‖ ≤ M)
    (hl : ∀ x ∈ ball c (8*r), ∀ i, Complex.exp (L x i) = f x i)
    (hb : ∀ x ∈ ball c (8*r), ∀ i, |(L x i).re| ≤ M) :
    Sheet V a P c r M L := by
  refine ⟨hL,fun _ hx _ hy => vector_lip hr hM hL hb hx hy,?_⟩
  intro j hj
  obtain ⟨z,hz,he,hb',hd⟩ := fixed_point hr hM hs hL hc hb hj
  have hz' : z ∈ ball c (8*r) := mem_ball.mpr (by linarith [mem_ball.mp hz])
  let G : Aff ι → Aff ι := fun x => periods j + L x
  have hG (x : Aff ι) (hx : x ∈ ball c (8*r)) : graph (expMap a ∘ G) x = (x,a*f x) := by
    refine Prod.ext ?_ ?_
    · rfl
    funext i
    change a i * Complex.exp (periods j i + L x i) = a i * f x i
    rw [Complex.exp_add,periods_exp,one_mul,hl x hx]
  have hfixed : G z = z := he
  have hg : graph (expMap a) z = (z,a*f z) := by
    have h := hG z hz'
    change (z,expMap a (G z)) = _ at h
    rw [hfixed] at h
    exact h
  have hsm : SmoothPoint V (graph (expMap a) z) := by rw [hg]; exact (hf.2 z hz').1
  refine ⟨z,hz,he,hb',?_,by rw [hg]; exact (hf.2 z hz').2.1⟩
  refine transverse_of_fixed (F := G) (analyticAt_const.add (hL z hz')) (analyticAt_expMap a z)
    (exp_injective ha z) hsm hfixed ?_ ?_
  · filter_upwards [isOpen_ball.mem_nhds hz'] with x hx
    rw [hG x hx]
    exact (hf.2 x hx).1.mem
  · unfold G
    rw [fderiv_const_add]
    exact hd


theorem solve_on_ball (ha : a ∈ torus ι) (hr : 0 < r) (hR : 1 ≤ R)
    (hs : 8 * logBound d R ≤ r) {f : Aff ι → Aff ι}
    (hf : Branch V a P (ball c (8*r)) (R ^ d) f) :
    ∃ L, Sheet V a P c r (logBound d R) L := by
  obtain ⟨L,hL,hl,hc⟩ := hf.logarithm (by positivity) hR
  have hM := logBound_pos d hR
  have hb (x : Aff ι) (hx : x ∈ ball c (8*r)) (i : ι) :
      |(L x i).re| ≤ logBound d R :=
    ((hl x hx).2 i).trans (le_add_of_nonneg_right Real.pi_pos.le)
  exact ⟨L,solve_on_ball_with ha hr hM hs hf hL hc (fun x hx => (hl x hx).1) hb⟩

theorem logBound_sublinear (d : ℕ) :
    Tendsto (fun R : ℝ => logBound d R / R) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hp : Tendsto (fun R : ℝ => Real.pi / R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  simpa only [logBound,add_div,mul_div_assoc,mul_zero,zero_add] using
    (h.const_mul (d : ℝ)).add hp

theorem logBound_small (d : ℕ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ R : ℝ in atTop, 8 * logBound d R ≤ b * R := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (logBound_sublinear d).eventually (Iio_mem_nhds (show 0 < b/8 by positivity))] with R hR h
  have he := (div_lt_iff₀ hR).mp (show logBound d R / R < b/8 from h)
  linarith

/-- Every sufficiently large ball centered on an integral period ray,
with a fixed positive aperture, has a common sheet of solutions. -/
theorem sheets (hc : ClosedIn V (univ ×ˢ torus ι)) (h : (idealOf V).IsPrime)
    (hd : Dominates univ V) (ha : a ∈ torus ι) (hp : ∃ p ∈ V, polyAt P p ≠ 0) :
    ∃ (k : ι → ℤ) (b : ℝ) (d : ℕ), 0 < b ∧ ∀ᶠ R : ℝ in atTop,
      8 * logBound d R ≤ b * R ∧
      ∃ L, Sheet V a P ((R : ℂ) • periods k) (b * R) (logBound d R) L := by
  obtain ⟨A,d,hA,hB⟩ := branches hc h hd ha hp
  obtain ⟨k,c,hs,hc'⟩ := large_balls hA
  let b := c / 8
  have hb : 0 < b := by unfold b; positivity
  refine ⟨k,b,2*d,hb,?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ),hc',logBound_small (2*d) hb,
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).eventually hB] with R hR hU hsmall hbr
  have hR0 := zero_lt_one.trans_le hR
  obtain ⟨f,hf⟩ := hbr _ isOpen_ball ⟨_,mem_ball_self (mul_pos hs hR0)⟩ (convex_ball _ _) hU
  have he : c * R = 8 * (b * R) := by unfold b; ring
  rw [he,← pow_mul] at hf
  exact ⟨hsmall,solve_on_ball ha (mul_pos hb hR0) hR hsmall hf⟩

end SEAC.Dom
