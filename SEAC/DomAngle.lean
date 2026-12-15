import SEAC.DomPhase

/-!
# Bounded argument of an algebraic branch along a real ray
-/
noncomputable section
namespace SEAC.Dom
open Filter Topology Set EAC21 MvPolynomial
open scoped Classical BigOperators
variable {ι σ : Type} [Fintype ι] [Fintype σ]

open EAC21.Separating

theorem angleExp_period (θ : ℝ) (n : ℤ) :
    angleExp (θ + n * (2 * Real.pi)) = angleExp θ := by
  unfold angleExp
  push_cast
  rw [add_mul,mul_assoc (n : ℂ),Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]

/-- A continuous argument which misses a single phase cannot move across
any of its integral translates. -/
theorem angle_bounded {f : ℝ → ℝ} {θ : ℝ}
    (hc : ∀ᶠ t in atTop, ContinuousAt f t)
    (hm : ∀ᶠ t in atTop, angleExp (f t) ≠ angleExp θ) :
    ∃ B : ℝ, ∀ᶠ t in atTop, |f t| ≤ B := by
  obtain ⟨T,hT⟩ := eventually_atTop.1 (hc.and hm)
  have hcon : ContinuousOn f (Ici T) := fun t ht => (hT t ht).1.continuousWithinAt
  have hav (t : ℝ) (ht : T ≤ t) (j : ℤ) : f t ≠ θ + j * (2 * Real.pi) := by
    intro he
    apply (hT t ht).2
    rw [he,angleExp_period]
  obtain ⟨n,hn⟩ := exists_nat_gt (|f T - θ| / (2 * Real.pi))
  have h0 := abs_lt.mp ((div_lt_iff₀ (by positivity)).mp hn)
  let a : ℝ := θ + ((-(n : ℤ) : ℤ) : ℝ) * (2 * Real.pi)
  let b : ℝ := θ + ((n : ℤ) : ℝ) * (2 * Real.pi)
  have ha : a < f T := by unfold a; push_cast; linarith [h0.1]
  have hb : f T < b := by unfold b; push_cast; linarith [h0.2]
  refine ⟨max (-a) b,?_⟩
  filter_upwards [eventually_ge_atTop T] with t ht
  have hl : a ≤ f t := by
    by_contra! h
    obtain ⟨u,hu,he⟩ := isPreconnected_Ici.intermediate_value (mem_Ici.mpr ht)
      (show T ∈ Ici T by simp) hcon (show a ∈ Icc (f t) (f T) from ⟨h.le,ha.le⟩)
    exact hav _ hu (-(n : ℤ)) he
  have hr : f t ≤ b := by
    by_contra! h
    obtain ⟨u,hu,he⟩ := isPreconnected_Ici.intermediate_value (show T ∈ Ici T by simp)
      (mem_Ici.mpr ht) hcon (show b ∈ Icc (f T) (f t) from ⟨hb.le,h.le⟩)
    exact hav _ hu n he
  exact abs_le.mpr ⟨neg_le.mpr ((neg_le_neg hl).trans (le_max_left _ _)),
    hr.trans (le_max_right _ _)⟩

omit [Fintype ι] in
theorem continuous_ray (v : Aff ι) : Continuous (ray v) :=
  Complex.continuous_ofReal.smul continuous_const

/-- No definability is imposed on the chosen logarithm, nor on its
lift. Only the equations for regular points of the fibre were used. -/
theorem bounded_log_im {q : Ideal (AmbientPoly ι)} (F : Family q) (b v : Aff ι)
    (a : ℂ) (i : ι ⊕ ι) {f : ℝ → ℂ}
    (hc : ∀ᶠ t in atTop, ContinuousAt f t)
    (hm : ∀ᶠ t in atTop, ∃ w ∈ regularFibre F (specialize F.free b (ray v t)),
      Complex.exp (f t) = w i / a) :
    ∃ B : ℝ, ∀ᶠ t in atTop, |(f t).im| ≤ B := by
  obtain ⟨θ,hθ⟩ := regular_phase_tail F b v i a
  refine angle_bounded (θ := θ) (f := fun t => (f t).im) ?_ ?_
  · filter_upwards [hc] with t ht using Complex.continuous_im.continuousAt.comp ht
  · filter_upwards [hθ,hm] with t ht h
    obtain ⟨w,hw,he⟩ := h
    rw [← phase_exp,he]
    exact ht w hw

end SEAC.Dom
