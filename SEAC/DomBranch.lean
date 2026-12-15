import SEAC.DomRegular
import Mathlib.Analysis.Convex.Contractible

/-!
# Analytic lifting on arbitrary convex open sets
-/
noncomputable section
namespace SEAC.Dom
open Filter Topology Set EAC21 MvPolynomial
open scoped Classical BigOperators
variable {ι σ : Type} [Fintype ι] [Fintype σ]

open EAC21.Separating

variable {p : Ideal (MvPolynomial σ ℂ)} {F : Family p} {Q : MvPolynomial σ ℂ}

/-- The covering lifts every analytic map from a convex open domain.
The lift is analytic by the implicit function theorem and uniqueness. -/
theorem Projection.lift (H : Projection F Q) (h : Regular F H.D)
    {w : Aff σ} (hw : w ∈ zeroLocus ℂ p) (hm : F.project w ∈ principal H.D)
    {U : Set (Aff ι)} (ho : IsOpen U) (hn : U.Nonempty) (hc : Convex ℝ U)
    {f : Aff ι → Aff F.free} (hf : AnalyticOnNhd ℂ f U) (hu : MapsTo f U (principal H.D)) :
    ∃ g : Aff ι → Aff σ, AnalyticOnNhd ℂ g U ∧
      ∀ x ∈ U, g x ∈ zeroLocus ℂ p ∧ F.project (g x) = f x := by
  have := hc.contractibleSpace hn
  have := ho.locallyPathConnectedSpace
  obtain ⟨x₀,hx⟩ := hn
  let a₀ : U := ⟨x₀,hx⟩
  let φ : ContinuousMap U (principal H.D) := ⟨fun x => ⟨f x.val,hu x.property⟩,
    (continuousOn_iff_continuous_domRestrict.mp hf.continuousOn).subtype_mk _⟩
  obtain ⟨v,hv⟩ := H.surjective h hw hm (φ a₀)
  obtain ⟨G,⟨_,hG⟩,_⟩ := (H.cover h).existsUnique_continuousMap_lifts φ a₀ v hv
  let g : Aff ι → Aff σ := fun x => if ht : x ∈ U then (G ⟨x,ht⟩).val else 0
  have he (x : U) : g x.val = (G x).val := by simp [g,x.property]
  have hg : ContinuousOn g U := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hge : U.domRestrict g = Subtype.val ∘ G := funext he
    rw [hge]
    exact continuous_subtype_val.comp G.continuous
  have hgp (x : Aff ι) (hx : x ∈ U) : g x ∈ zeroLocus ℂ p ∧ F.project (g x) = f x := by
    let y : U := ⟨x,hx⟩
    rw [show g x = (G y).val from he y]
    exact ⟨(G y).property.1,congrArg Subtype.val (congrFun hG y)⟩
  refine ⟨g,?_,hgp⟩
  intro x hx
  obtain ⟨hl,hr⟩ := hgp x hx
  obtain ⟨ψ,hψ,_,_,hψl⟩ := h.chart hl (hr.symm ▸ (hu hx))
  rw [hr] at hψ
  apply (hψ.comp (hf x hx)).congr
  filter_upwards [(hg.continuousAt (ho.mem_nhds hx)).eventually hψl,ho.mem_nhds hx] with y hy hU
  have hgy := hgp y hU
  exact (congrArg ψ hgy.2.symm).trans (hy hgy.1)

end SEAC.Dom
