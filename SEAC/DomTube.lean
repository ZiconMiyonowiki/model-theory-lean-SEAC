import SEAC.DomDirection
import SEAC.DomAngle
import SEAC.DomLog

/-!
# Analytic continuation over an entire truncated cone
-/
noncomputable section
namespace SEAC.Dom
open Filter Topology Set EAC21 MvPolynomial
open scoped Classical BigOperators
variable {ι σ : Type} [Fintype ι] [Fintype σ]

open Metric

variable {v : Aff ι} {b R : ℝ}

/-- The union of overlapping balls about the positive real ray. -/
def cone (v : Aff ι) (b R : ℝ) : Set (Aff ι) :=
  {x | ∃ t : ℝ, R ≤ t ∧ x ∈ ball (ray v t) (8 * (b * t))}

theorem cone_open (v : Aff ι) (b R : ℝ) : IsOpen (cone v b R) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨t,ht,hx⟩
  exact mem_of_superset (isOpen_ball.mem_nhds hx) fun _ hx' => ⟨t,ht,hx'⟩

theorem cone_nonempty (v : Aff ι) (hb : 0 < b) (hR : 0 < R) : (cone v b R).Nonempty :=
  ⟨ray v R,R,le_rfl,mem_ball_self (by positivity)⟩

theorem ball_in_cone (v : Aff ι) (b : ℝ) {t R : ℝ} (ht : R ≤ t) :
    ball (ray v t) (8 * (b * t)) ⊆ cone v b R := fun _ hx => ⟨t,ht,hx⟩

theorem cone_convex (v : Aff ι) (b R : ℝ) : Convex ℝ (cone v b R) := by
  rintro x ⟨s,hs,hx⟩ y ⟨t,ht,hy⟩ u w hu hw huw
  refine ⟨u*s+w*t,?_,?_⟩
  · calc R = u*R+w*R := by rw [← add_mul,huw,one_mul]
         _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hs hu) (mul_le_mul_of_nonneg_left ht hw)
  rw [mem_ball,dist_eq_norm] at hx hy ⊢
  have he : u • x + w • y - ray v (u*s+w*t) = u • (x-ray v s) + w • (y-ray v t) := by
    simp only [ray,Complex.coe_smul,add_smul,mul_smul,smul_sub]
    abel
  rw [he]
  refine lt_of_le_of_lt (norm_add_le _ _) ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hu,Real.norm_of_nonneg hw]
  have h1 := mul_le_mul_of_nonneg_left hx.le hu
  have h2 := mul_le_mul_of_nonneg_left hy.le hw
  have he' : 8 * (b * (u*s+w*t)) = u*(8*(b*s)) + w*(8*(b*t)) := by ring
  rw [he']
  by_cases h : 0 < u
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx h) h2
  · exact add_lt_add_of_le_of_lt h1 (mul_lt_mul_of_pos_left hy (by linarith))

/-- On the entire cone, the multiplicative coordinates have a common
analytic logarithm, without normalization at any moving center. -/
theorem cone_log (hb : 0 < b) (hR : 0 < R) {f : Aff ι → Aff ι}
    (hf : AnalyticOnNhd ℂ f (cone v b R)) (hn : ∀ x ∈ cone v b R, f x ∈ torus ι) :
    ∃ L : Aff ι → Aff ι, AnalyticOnNhd ℂ L (cone v b R) ∧
      ∀ x ∈ cone v b R, ∀ i, Complex.exp (L x i) = f x i := by
  have hsc : IsSimplyConnected (cone v b R) := by
    have := (cone_convex v b R).contractibleSpace (cone_nonempty v hb hR)
    exact (inferInstance : SimplyConnectedSpace (cone v b R))
  have ho := cone_open v b R
  have hl (i : ι) : ∃ g : Aff ι → ℂ, AnalyticOnNhd ℂ g (cone v b R) ∧
      ∀ x ∈ cone v b R, Complex.exp (g x) = f x i := by
    have ha : AnalyticOnNhd ℂ (fun x => f x i) (cone v b R) :=
      fun x hx => analyticAt_pi_iff.mp (hf x hx) i
    obtain ⟨g,hg,he⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsc ho ha.continuousOn
      (by rintro ⟨x,hx,e⟩; exact hn _ hx i e)
    refine ⟨g,?_,fun _ hx => he hx⟩
    intro x hx
    exact analytic_log (ha x hx) (hg.continuousAt (ho.mem_nhds hx))
      ((ho.eventually_mem hx).mono (fun _ hy => he hy))
  choose g hg he using hl
  exact ⟨fun x i => g i x,fun x hx => analyticAt_pi_iff.mpr (fun i => hg i x hx),
    fun x hx i => he i x hx⟩

end SEAC.Dom
