import SEAC.DomFibre
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Normalized holomorphic logarithms and their real parts
-/
noncomputable section
namespace SEAC.Dom
open Filter Topology Set EAC21 MvPolynomial
open scoped Classical BigOperators
variable {ι σ : Type} [Fintype ι] [Fintype σ]

open Metric

variable {U : Set (Aff ι)} {c : Aff ι} {s : ℝ}

theorem analytic_log {f L : Aff ι → ℂ} {x : Aff ι} (hf : AnalyticAt ℂ f x)
    (hL : ContinuousAt L x) (he : ∀ᶠ y in 𝓝 x, Complex.exp (L y) = f y) :
    AnalyticAt ℂ L x := by
  have hg : AnalyticAt ℂ (fun y => f y / Complex.exp (L x)) x := by
    simp only [div_eq_mul_inv]
    exact hf.mul analyticAt_const
  have hl : f x / Complex.exp (L x) ∈ Complex.slitPlane := by
    rw [← he.self_of_nhds,div_self (Complex.exp_ne_zero _)]
    simp
  have ha := (hg.clog hl).add (analyticAt_const (v := L x))
  have ht : Tendsto (fun y => (L y - L x).im) (𝓝 x) (𝓝 0) := by
    have ht := Complex.continuous_im.continuousAt.comp
      (hL.sub (continuousAt_const (y := L x)))
    simpa only [ContinuousAt,Function.comp_def,Pi.sub_apply,sub_self,Complex.zero_im] using ht
  apply ha.congr
  filter_upwards [he,ht.eventually (lt_mem_nhds (neg_lt_zero.mpr Real.pi_pos)),
    ht.eventually (Iio_mem_nhds Real.pi_pos)] with y hy hlo hhi
  change Complex.log (f y / Complex.exp (L x)) + L x = L y
  rw [← hy,← Complex.exp_sub,Complex.log_exp hlo (le_of_lt hhi),sub_add_cancel]

theorem log_at_center {f : Aff ι → ℂ} (hs : 0 < s) (hf : AnalyticOnNhd ℂ f (ball c s))
    (hn : ∀ x ∈ ball c s, f x ≠ 0) :
    ∃ L : Aff ι → ℂ, AnalyticOnNhd ℂ L (ball c s) ∧ L c = Complex.log (f c) ∧
      ∀ x ∈ ball c s, Complex.exp (L x) = f x := by
  have hc := mem_ball_self (x := c) hs
  have hsc : IsSimplyConnected (ball c s) := by
    have := (convex_ball c s).contractibleSpace ⟨c,hc⟩
    exact (inferInstance : SimplyConnectedSpace (ball c s))
  obtain ⟨g,hg,he⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsc isOpen_ball hf.continuousOn
    (by rintro ⟨x,hx,e⟩; exact hn _ hx e)
  let L (x : Aff ι) := g x - g c + Complex.log (f c)
  have hL : ContinuousOn L (ball c s) := (hg.sub continuousOn_const).add continuousOn_const
  have h (x : Aff ι) (hx : x ∈ ball c s) : Complex.exp (L x) = f x := by
    have he' (z : Aff ι) (hz : z ∈ ball c s) : Complex.exp (g z) = f z := he hz
    unfold L
    rw [Complex.exp_add,Complex.exp_sub,Complex.exp_log (hn c hc),he' _ hx,he' _ hc,
      div_mul_cancel₀ _ (hn c hc)]
  refine ⟨L,?_,by simp [L],h⟩
  intro x hx
  exact analytic_log (hf x hx) (hL.continuousAt (isOpen_ball.mem_nhds hx))
    ((isOpen_ball.eventually_mem hx).mono h)

theorem log_real_bound {w : ℂ} {r : ℝ} {d : ℕ} (hr : 0 < r)
    (h : ‖Complex.exp w‖ ≤ r ^ d) (hi : ‖(Complex.exp w)⁻¹‖ ≤ r ^ d) :
    |w.re| ≤ d * Real.log r := by
  rw [Complex.norm_exp] at h
  rw [← Complex.exp_neg,Complex.norm_exp,Complex.neg_re] at hi
  have hpow : Real.exp (d * Real.log r) = r ^ d := by
    rw [Real.exp_nat_mul, Real.exp_log hr]
  rw [← hpow,Real.exp_le_exp] at h hi
  exact abs_le.mpr ⟨neg_le.mpr hi,h⟩

variable {V : Set (Ambient ι)} {a : Aff ι} {P : AmbientPoly ι}

/-- The same branch of the logarithm is used throughout each ball. -/
theorem Branch.logarithm {r : ℝ} {d : ℕ} (hs : 0 < s) (hr : 1 ≤ r) {f : Aff ι → Aff ι}
    (h : Branch V a P (ball c s) (r ^ d) f) :
    ∃ L : Aff ι → Aff ι, AnalyticOnNhd ℂ L (ball c s) ∧
      (∀ x ∈ ball c s, (∀ i, Complex.exp (L x i) = f x i) ∧
        ∀ i, |(L x i).re| ≤ d * Real.log r) ∧ ‖L c‖ ≤ d * Real.log r + Real.pi := by
  choose g hg he hexp using fun i : ι => log_at_center (f := fun x => f x i) hs
    (fun x hx => analyticAt_pi_iff.mp (h.1 x hx) i) (fun x hx => (h.2 x hx).2.2.1 i)
  have hb (x : Aff ι) (hx : x ∈ ball c s) (i : ι) :
      |(g i x).re| ≤ d * Real.log r := by
    have hm := (h.2 x hx).2.2.2 i
    rw [← hexp i x hx] at hm
    exact log_real_bound (zero_lt_one.trans_le hr) hm.1 hm.2
  refine ⟨fun x i => g i x,fun x hx => analyticAt_pi_iff.mpr (fun i => hg i x hx),
    fun x hx => ⟨fun i => hexp i x hx,hb x hx⟩,?_⟩
  have hh : 0 ≤ d * Real.log r := mul_nonneg (Nat.cast_nonneg d) (Real.log_nonneg hr)
  apply (pi_norm_le_iff_of_nonneg (add_nonneg hh Real.pi_pos.le)).mpr
  intro i
  refine (Complex.norm_le_abs_re_add_abs_im (g i c)).trans
    (add_le_add (hb c (mem_ball_self hs) i) ?_)
  rw [he,Complex.log_im]
  exact Complex.abs_arg_le_pi _

end SEAC.Dom
