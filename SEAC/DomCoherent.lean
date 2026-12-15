import SEAC.DomTube
import SEAC.DomCone

/-!
# One analytic logarithm for all large scales on a generic ray
-/
noncomputable section
namespace SEAC.Dom
open Filter Topology Set EAC21 MvPolynomial
open scoped Classical BigOperators
variable {ι σ : Type} [Fintype ι] [Fintype σ]

open Metric EAC21.Separating

variable {V : Set (Ambient ι)} {P : AmbientPoly ι} {a : Aff ι}

/-- A lift over a whole truncated cone with an analytic logarithm whose
imaginary parts are bounded along the central ray. -/
def ConeLift (V : Set (Ambient ι)) (a : Aff ι) (P : AmbientPoly ι) (v : Aff ι)
    (b R : ℝ) (d : ℕ) (f L : Aff ι → Aff ι) : Prop :=
  AnalyticOnNhd ℂ L (cone v b R) ∧
  (∀ x ∈ cone v b R, ∀ i, Complex.exp (L x i) = f x i) ∧
  (∀ t : ℝ, R ≤ t → Branch V a P (ball (ray v t) (8 * (b*t))) (t ^ d) f) ∧
  ∀ i, ∃ B : ℝ, ∀ᶠ t : ℝ in atTop, |(L (ray v t) i).im| ≤ B

/-- The allowed directions include every integral point where one
nonzero homogeneous polynomial does not vanish. -/
theorem cone_lifts (hc : ClosedIn V (univ ×ˢ torus ι)) (h : (idealOf V).IsPrime)
    (hd : Dominates univ V) (ha : a ∈ torus ι) (hp : ∃ p ∈ V, polyAt P p ≠ 0) :
    ∃ (D : MvPolynomial ι ℂ) (n d : ℕ), D ≠ 0 ∧ D.IsHomogeneous n ∧
      ∀ k : ι → ℤ, eval (periods k) D ≠ 0 →
        ∃ (b R : ℝ) (f L : Aff ι → Aff ι), 0 < b ∧ 1 ≤ R ∧
          ConeLift V a P (periods k) b R d f L := by
  obtain ⟨A,d,F,y,R₀,hA,hl⟩ := general_lift hc h hd ha hp
  refine ⟨_,A.totalDegree,2*d,top_nonzero hA,homogeneousComponent_isHomogeneous _ _,?_⟩
  intro k hk
  obtain ⟨s,hs,hb⟩ := large_balls_at hk
  let b := s/8
  let v := periods k
  have hb0 : 0 < b := by unfold b; positivity
  obtain ⟨R,hR⟩ := eventually_atTop.1 ((eventually_ge_atTop (1 : ℝ)).and
    (((tendsto_pow_atTop (by decide : 2 ≠ 0)).eventually (eventually_ge_atTop R₀)).and hb))
  have hR1 : 1 ≤ R := (hR R le_rfl).1
  have hR0 : 0 < R := zero_lt_one.trans_le hR1
  have hu (t : ℝ) (ht : R ≤ t) (x : Aff ι) (hx : x ∈ ball (ray v t) (8 * (b*t))) :
      ‖x‖ ≤ t ^ 2 ∧ eval x A ≠ 0 ∧ ‖(eval x A)⁻¹‖ ≤ t ^ 2 := by
    apply (hR t ht).2.2 x
    rw [show s*t = 8*(b*t) by unfold b; ring]
    exact hx
  obtain ⟨f,hf,hf'⟩ := hl (cone v b R) (cone_open _ _ _) (cone_nonempty v hb0 hR0)
    (cone_convex _ _ _) (by rintro x ⟨t,ht,hx⟩; exact (hu t ht x hx).2.1)
  obtain ⟨L,hL,hL'⟩ := cone_log hb0 hR0 hf (fun x hx => (hf' x hx).2.2.1)
  refine ⟨b,R,f,L,hb0,hR1,hL,hL',?_,?_⟩
  · intro t ht
    have hsub := ball_in_cone v b ht
    refine ⟨hf.mono hsub,?_⟩
    intro x hx
    obtain ⟨hm,hn,htor,_,hbound⟩ := hf' x (hsub hx)
    refine ⟨hm,hn,htor,?_⟩
    rw [pow_mul]
    exact hbound _ (hR _ ht).2.1 (hu t ht x hx).1 (hu t ht x hx).2.2
  · intro i
    have hcen (t : ℝ) (ht : R ≤ t) : ray v t ∈ cone v b R := by
      have ht0 := hR0.trans_le ht
      exact ⟨t,ht,mem_ball_self (by positivity)⟩
    apply bounded_log_im (f := fun t => L (ray v t) i) F y v (a i) (Sum.inl i)
    · filter_upwards [eventually_ge_atTop R] with t ht
      exact (analyticAt_pi_iff.mp (hL _ (hcen t ht)) i).continuousAt.comp
        (continuous_ray v).continuousAt
    · filter_upwards [eventually_ge_atTop R] with t ht
      obtain ⟨w,hw,hz,hj,he⟩ := (hf' _ (hcen t ht)).2.2.2.1
      exact ⟨w,⟨hw,hz,hj⟩,(hL' _ (hcen t ht) i).trans (he i)⟩

variable {v : Aff ι} {b R : ℝ} {d : ℕ} {f L : Aff ι → Aff ι}

theorem ConeLift.sheets (hl : ConeLift V a P v b R d f L) (ha : a ∈ torus ι)
    (hb : 0 < b) :
    ∀ᶠ t : ℝ in atTop, 8 * logBound (d+1) t ≤ b*t ∧
      Sheet V a P (ray v t) (b*t) (logBound (d+1) t) L := by
  have him : ∀ᶠ t : ℝ in atTop, ∀ i, |(L (ray v t) i).im| ≤ Real.log t := by
    apply eventually_all.mpr
    intro i
    obtain ⟨B,hB⟩ := hl.2.2.2 i
    filter_upwards [hB,Real.tendsto_log_atTop.eventually (eventually_ge_atTop B)]
      with t ht ht' using ht.trans ht'
  filter_upwards [him,logBound_small (d+1) hb,eventually_ge_atTop R,
    eventually_ge_atTop (1 : ℝ)] with t hI hS ht h1
  have ht0 := zero_lt_one.trans_le h1
  have hsub := ball_in_cone v b ht
  have hB := hl.2.2.1 t ht
  have hre (x : Aff ι) (hx : x ∈ ball (ray v t) (8 * (b*t))) (i : ι) :
      |(L x i).re| ≤ d * Real.log t := by
    have he := (hB.2 _ hx).2.2.2 i
    rw [← hl.2.1 _ (hsub hx)] at he
    exact log_real_bound ht0 he.1 he.2
  have hM := logBound_pos (d+1) h1
  refine ⟨hS,solve_on_ball_with ha (mul_pos hb ht0) hM hS hB (hl.1.mono hsub) ?_
    (fun x hx => hl.2.1 _ (hsub hx)) ?_⟩
  · apply (pi_norm_le_iff_of_nonneg hM.le).mpr
    intro i
    refine (Complex.norm_le_abs_re_add_abs_im _).trans
      ((add_le_add (hre _ (mem_ball_self (by positivity)) i) (hI i)).trans ?_)
    unfold logBound
    push_cast
    linarith [Real.pi_pos]
  · intro x hx i
    refine (hre x hx i).trans ?_
    unfold logBound
    push_cast
    linarith [Real.pi_pos,Real.log_nonneg h1]

end SEAC.Dom
