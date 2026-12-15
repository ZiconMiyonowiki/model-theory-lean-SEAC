import SEAC.DomCover
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Unramified covering after a single restriction on the base
-/
noncomputable section
namespace SEAC.Dom
open Filter Topology Set EAC21 MvPolynomial
open scoped Classical BigOperators
variable {ι σ : Type} [Fintype ι] [Fintype σ]

open EAC21.Separating

variable {p : Ideal (MvPolynomial σ ℂ)} {F : Family p} {Q : MvPolynomial σ ℂ}

def Regular (F : Family p) (D : MvPolynomial F.free ℂ) : Prop :=
  ∀ w ∈ zeroLocus ℂ p, F.project w ∈ principal D →
    eval w F.jac ≠ 0 ∧ ∀ᶠ v in 𝓝 w, v ∈ zeroLocus ℂ p ↔ F.system v = 0

theorem regular_projection [hp : p.IsPrime] (F : Family p) (hQ : Q ∉ p) :
    ∃ H : Projection F Q, Regular F H.D := by
  obtain ⟨r,hr,he⟩ := F.isolate
  have hn : r * F.jac * Q ∉ p := fun hm =>
    F.jac_not_mem ((hp.mem_or_mem ((hp.mem_or_mem hm).resolve_right hQ)).resolve_left hr)
  obtain ⟨H⟩ := projection_exists F hn
  have hd := (map_dvd (Ideal.Quotient.mk p) (dvd_mul_left Q (r * F.jac))).trans H.divides
  refine ⟨⟨H.D,H.nonzero,H.bounded,hd⟩,?_⟩
  intro w hw hm
  have h := H.nonvanishing hw hm
  rw [map_mul,map_mul,mul_ne_zero_iff,mul_ne_zero_iff] at h
  refine ⟨h.1.2,?_⟩
  filter_upwards [(analyticAt_eval_base r w).continuousAt.eventually_ne h.1.1] with v hv
  rw [he v hv]
  exact ⟨fun h' => funext h',fun h' i => congrFun h' i⟩

omit [Fintype σ] in
theorem system_zero {w : Aff σ} (hw : w ∈ zeroLocus ℂ p) (F : Family p) : F.system w = 0 := by
  funext i
  change eval w (F.eqn i) = 0
  rw [← aeval_eq_eval]
  exact hw _ (F.mem i)

variable {D : MvPolynomial F.free ℂ}

/-- A local analytic section including uniqueness on all nearby points
of the affine variety. -/
theorem Regular.chart (h : Regular F D) {w : Aff σ} (hw : w ∈ zeroLocus ℂ p)
    (hm : F.project w ∈ principal D) :
    ∃ g : Aff F.free → Aff σ, AnalyticAt ℂ g (F.project w) ∧ g (F.project w) = w ∧
      (∀ᶠ y in 𝓝 (F.project w), g y ∈ zeroLocus ℂ p ∧ F.project (g y) = y) ∧
      ∀ᶠ z in 𝓝 w, z ∈ zeroLocus ℂ p → g (F.project z) = z := by
  obtain ⟨hj,he⟩ := h _ hw hm
  obtain ⟨ψ,hψ,hψa,hψl,hψr⟩ :=
    analytic_inverse (F.chartMap_analytic w) (F.chartMap_bijective hj)
  have h0 : F.chartMap w = (F.project w,0) := Prod.ext rfl (system_zero hw F)
  rw [h0] at hψ hψa hψr
  let g (y : Aff F.free) := ψ (y,0)
  have ha : AnalyticAt ℂ (fun y : Aff F.free => (y,(0 : Aff F.Dep))) (F.project w) :=
    analyticAt_id.prod analyticAt_const
  have hg : AnalyticAt ℂ g (F.project w) := hψa.comp (f := fun y => (y,0)) ha
  refine ⟨g,hg,hψ,?_,?_⟩
  · have ht : Tendsto g (𝓝 (F.project w)) (𝓝 w) := by
      have hh : Tendsto g (𝓝 (F.project w)) (𝓝 (g (F.project w))) := hg.continuousAt
      rw [show g (F.project w) = w from hψ] at hh
      exact hh
    filter_upwards [ht.eventually he,ha.continuousAt.eventually hψr] with y hy hy'
    exact ⟨hy.mpr (congrArg Prod.snd hy'),congrArg Prod.fst hy'⟩
  · filter_upwards [hψl] with z hz hzw
    have hze : F.chartMap z = (F.project z,0) := Prod.ext rfl (system_zero hzw F)
    rw [hze] at hz
    exact hz


theorem Projection.cover (H : Projection F Q) (h : Regular F H.D) :
    IsCoveringMap (restricted (zeroLocus ℂ p) (principal H.D) F.project) := by
  refine cover_of_local F.project.continuous H.compact ?_
  intro w hw hm
  obtain ⟨g,hg,he,hg',hg''⟩ := h.chart hw hm
  exact ⟨g,hg.continuousAt,he,hg',hg''⟩


omit [Fintype σ] in
/-- A complex line joining two points of the principal open meets
the complement in at most finitely many points. -/
theorem principal_join {A : MvPolynomial σ ℂ} {x y : Aff σ}
    (hx : x ∈ principal A) (hy : y ∈ principal A) : JoinedIn (principal A) x y := by
  let l (t : ℂ) := x + t • (y - x)
  have h0 : l 0 = x := by simp [l]
  have h1 : l 1 = y := by simp [l]
  have hc : Continuous l := continuous_const.add (continuous_id.smul continuous_const)
  have poly (P : MvPolynomial σ ℂ) : ∃ p : Polynomial ℂ, ∀ t, eval (l t) P = p.eval t := by
    induction P using MvPolynomial.induction_on with
    | C c => exact ⟨Polynomial.C c,fun t => by simp⟩
    | add P Q hp hq =>
      obtain ⟨p,hp⟩ := hp
      obtain ⟨q,hq⟩ := hq
      exact ⟨p+q,fun t => by rw [map_add,hp,hq,Polynomial.eval_add]⟩
    | mul_X P i hp =>
      obtain ⟨p,hp⟩ := hp
      refine ⟨p * (Polynomial.C (x i) + Polynomial.X * Polynomial.C (y i - x i)),fun t => ?_⟩
      simp only [map_mul,hp,eval_X,Polynomial.eval_mul,Polynomial.eval_add,
        Polynomial.eval_C,Polynomial.eval_X]
      rfl
  obtain ⟨p,hp⟩ := poly A
  have hn0 : p.eval 0 ≠ 0 := by rw [← hp,h0]; exact hx
  have hn1 : p.eval 1 ≠ 0 := by rw [← hp,h1]; exact hy
  have hn : p ≠ 0 := fun e => hn0 (by rw [e,Polynomial.eval_zero])
  let U := {t | p.IsRoot t}ᶜ
  have hU : IsPathConnected U :=
    (Polynomial.finite_setOfPred_isRoot hn).countable.isPathConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num)
  have hu : l '' U ⊆ principal A := by
    rintro _ ⟨t,ht,rfl⟩
    change eval (l t) A ≠ 0
    rw [hp]
    exact ht
  exact ((hU.image hc).joinedIn x ⟨0,hn0,h0⟩ y ⟨1,hn1,h1⟩).mono hu

theorem Projection.surjective (H : Projection F Q) (h : Regular F H.D)
    {w : Aff σ} (hw : w ∈ zeroLocus ℂ p) (hm : F.project w ∈ principal H.D) :
    Function.Surjective (restricted (zeroLocus ℂ p) (principal H.D) F.project) := by
  have : PathConnectedSpace (principal H.D) :=
    isPathConnected_iff_pathConnectedSpace.mp ⟨_,hm,fun _ ht => principal_join hm ht⟩
  intro y
  obtain ⟨z,hz⟩ := (H.cover h).comp_subtypeVal_pathComponent_surjective ⟨w,hw,hm⟩ y
  exact ⟨z.val,hz⟩

end SEAC.Dom
