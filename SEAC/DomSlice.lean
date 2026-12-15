import SEAC.DomBranch

/-!
# Specializing the extra free coordinates and retaining smoothness
-/
noncomputable section
namespace SEAC.Dom
open Filter Topology Set EAC21 MvPolynomial
open scoped Classical BigOperators
variable {ι σ : Type} [Fintype ι] [Fintype σ]

open EAC21.Separating

def orderCoords (ι : Type) [Fintype ι] : Ambient ι →L[ℂ] Aff (ι ⊕ ι) :=
  ContinuousLinearMap.pi fun i => Sum.elim
    (fun j => (ContinuousLinearMap.proj j : Aff ι →L[ℂ] ℂ).comp
      (ContinuousLinearMap.snd ℂ (Aff ι) (Aff ι)))
    (fun j => (ContinuousLinearMap.proj j : Aff ι →L[ℂ] ℂ).comp
      (ContinuousLinearMap.fst ℂ (Aff ι) (Aff ι))) i

theorem orderCoords_eq : ⇑(orderCoords ι) = coords := by
  funext w i
  cases i <;> rfl

theorem orderCoords_surjective : Function.Surjective (orderCoords ι) := by
  intro w
  refine ⟨(w ∘ Sum.inr,w ∘ Sum.inl),?_⟩
  funext i
  cases i <;> rfl

variable {V : Set (Ambient ι)}

omit [Fintype ι] in
theorem locus_iff (hc : ClosedIn V (univ ×ˢ torus ι)) (w : Ambient ι) (hm : w.2 ∈ torus ι) :
    w ∈ V ↔ coords w ∈ zeroLocus ℂ (idealOf V) := by
  constructor
  · intro hw P hp
    exact mem_vanishingIdeal_iff.mp hp _ (mem_image_of_mem _ hw)
  · intro hw
    apply hc.2 w ⟨mem_univ _,hm⟩
    intro P hP
    unfold polyAt
    rw [← aeval_eq_eval]
    apply hw
    rintro _ ⟨q,hq,rfl⟩
    rw [aeval_eq_eval]
    exact hP q hq

variable {F : Family (idealOf V)}

/-- Smoothness in the entire original variety, even when extra
independent multiplicative coordinates have subsequently been fixed. -/
theorem smooth_of_project (hc : ClosedIn V (univ ×ˢ torus ι)) {D : MvPolynomial F.free ℂ}
    (h : Regular F D) (w : Ambient ι) (hm : w.2 ∈ torus ι)
    (hw : coords w ∈ zeroLocus ℂ (idealOf V)) (hd : F.project (coords w) ∈ principal D) :
    SmoothPoint V w := by
  obtain ⟨hj,he⟩ := h _ hw hd
  have ha : AnalyticAt ℂ coords w := by
    rw [← orderCoords_eq (ι := ι)]
    exact (orderCoords ι).analyticAt w
  refine ⟨Aff F.Dep,inferInstance,inferInstance,inferInstance,F.system ∘ coords,
    (locus_iff hc w hm).mpr hw,(F.system_analytic _).comp ha,?_,?_⟩
  · filter_upwards [ha.continuousAt.eventually he, (continuous_snd.continuousAt (x := w)).eventually
      (torus_open.eventually_mem hm)] with v hv hv'
    exact (locus_iff hc v hv').trans hv
  · have hder : fderiv ℂ coords w = orderCoords ι := by
      rw [← orderCoords_eq (ι := ι),ContinuousLinearMap.fderiv]
    rw [fderiv_comp _ (F.system_analytic _).differentiableAt ha.differentiableAt,hder]
    exact (F.system_surjective hj).comp orderCoords_surjective

variable {J : Set (ι ⊕ ι)}

def specialize (J : Set (ι ⊕ ι)) (b x : Aff ι) : Aff J :=
  fun i => coords (x,b) i.val

omit [Fintype ι] in
theorem specialize_poly (b : Aff ι) (D : MvPolynomial J ℂ) :
    ∃ A : MvPolynomial ι ℂ, ∀ x, eval x A = eval (specialize J b x) D := by
  induction D using MvPolynomial.induction_on with
  | C c => exact ⟨C c,fun x => by simp⟩
  | add P Q hp hq =>
    obtain ⟨p,hp⟩ := hp
    obtain ⟨q,hq⟩ := hq
    exact ⟨p+q,fun x => by rw [map_add,map_add,hp,hq]⟩
  | mul_X P i hp =>
    obtain ⟨p,hp⟩ := hp
    obtain ⟨i,hi⟩ := i
    cases i with
    | inl j => exact ⟨p * C (b j),fun x => by rw [map_mul,map_mul,hp,eval_X,eval_C]; rfl⟩
    | inr j => exact ⟨p * X j,fun x => by rw [map_mul,map_mul,hp,eval_X,eval_X]; rfl⟩

theorem analytic_specialize (J : Set (ι ⊕ ι)) (b x : Aff ι) : AnalyticAt ℂ (specialize J b) x := by
  apply analyticAt_pi_iff.mpr
  rintro ⟨j|j,hj⟩
  · exact analyticAt_const
  · exact (ContinuousLinearMap.proj j : Aff ι →L[ℂ] ℂ).analyticAt x

theorem norm_specialize (J : Set (ι ⊕ ι)) {b x : Aff ι} {R : ℝ} (hb : ‖b‖ ≤ R) (hx : ‖x‖ ≤ R) :
    ‖specialize J b x‖ ≤ R := by
  apply (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans hx)).mpr
  rintro ⟨j|j,hj⟩
  · exact (norm_le_pi_norm b j).trans hb
  · exact (norm_le_pi_norm x j).trans hx

omit [Fintype ι] in
theorem recover_first (hF : ∀ i, Sum.inr i ∈ F.free) (b x : Aff ι)
    (w : Aff (ι ⊕ ι)) (he : F.project w = specialize F.free b x) :
    coords (x,w ∘ Sum.inl) = w := by
  funext j
  cases j with
  | inl => rfl
  | inr i => exact (congrFun he ⟨Sum.inr i,hF i⟩).symm

end SEAC.Dom
