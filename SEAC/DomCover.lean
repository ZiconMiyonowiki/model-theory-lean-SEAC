import SEAC.DomProjection
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Complex.BranchLogRoot

/-!
# Proper restriction of an unramified projection
-/
noncomputable section
namespace SEAC.Dom
open Filter Topology Set EAC21 MvPolynomial
open scoped Classical BigOperators
variable {ι σ : Type} [Fintype ι] [Fintype σ]

section Covering

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [T2Space X] [T2Space Y]

def restricted (s : Set X) (u : Set Y) (f : X → Y) (w : ↥(s ∩ f ⁻¹' u)) : u :=
  ⟨f w.val,w.property.2⟩

/-- A map with compact inverse images inside the target open, and local
two-sided inverses on the source, gives a covering of the target. -/
theorem cover_of_local {s : Set X} {u : Set Y} {f : X → Y} (hf : Continuous f)
    (hc : ∀ K : Set Y, K ⊆ u → IsCompact K → IsCompact (s ∩ f ⁻¹' K))
    (hl : ∀ x ∈ s, f x ∈ u →
      ∃ g : Y → X, ContinuousAt g (f x) ∧ g (f x) = x ∧
        (∀ᶠ y in 𝓝 (f x), g y ∈ s ∧ f (g y) = y) ∧
        ∀ᶠ z in 𝓝 x, z ∈ s → g (f z) = z) [CompactlyCoherentSpace u] :
    IsCoveringMap (restricted s u f) := by
  let T := s ∩ f ⁻¹' u
  let r : T → u := restricted s u f
  have hr : Continuous r := (hf.comp continuous_subtype_val).subtype_mk _
  have hp : IsProperMap r := by
    apply isProperMap_iff_isCompact_preimage.mpr
    refine ⟨hr,fun {K} hK => ?_⟩
    rw [IsEmbedding.subtypeVal.isCompact_iff]
    have hsub : Subtype.val '' K ⊆ u := by rintro _ ⟨y,_,rfl⟩; exact y.property
    have he : Subtype.val '' (r ⁻¹' K) = s ∩ f ⁻¹' (Subtype.val '' K) := by
      ext x
      constructor
      · rintro ⟨z,hz,rfl⟩
        exact ⟨z.property.1,r z,hz,rfl⟩
      · rintro ⟨hx,y,hy,he⟩
        let z : T := ⟨x,hx,hsub ⟨y,hy,he⟩⟩
        have hzy : r z = y := Subtype.ext he.symm
        exact ⟨z,by change r z ∈ K; rwa [hzy],rfl⟩
    rw [he]
    exact hc _ hsub (hK.image continuous_subtype_val)
  have ho : IsOpenMap r := by
    intro A hA
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨x,hx,rfl⟩
    rcases isOpen_induced_iff.mp hA with ⟨B,hB,rfl⟩
    obtain ⟨g,hg,he,hg',_⟩ := hl x.val x.property.1 x.property.2
    have hm : ∀ᶠ y in 𝓝 (f x.val), g y ∈ B :=
      hg.eventually (hB.mem_nhds (he.symm ▸ (show x.val ∈ B from hx)))
    have hv : Tendsto (Subtype.val : u → Y) (𝓝 (r x)) (𝓝 (f x.val)) :=
      continuous_subtype_val.continuousAt
    filter_upwards [hv.eventually hm,hv.eventually hg'] with y hy hy'
    exact ⟨⟨g y.val,hy'.1,by change f (g y.val) ∈ u; rw [hy'.2]; exact y.property⟩,hy,Subtype.ext hy'.2⟩
  have hloc : IsLocalHomeomorph r := by
    rw [isLocalHomeomorph_iff_isLocalHomeomorphOn_univ,
      isLocalHomeomorphOn_iff_isOpenEmbedding_restrict]
    intro x _
    obtain ⟨g,_,_,_,h⟩ := hl x.val x.property.1 x.property.2
    have ht : ∀ᶠ z in 𝓝 x, g (f z.val) = z.val := by
      filter_upwards [continuous_subtype_val.continuousAt.eventually h] with z hz
      exact hz z.property.1
    obtain ⟨A,hA,hAo,hx⟩ := mem_nhds_iff.mp ht
    refine ⟨A,hAo.mem_nhds hx,IsOpenEmbedding.of_continuous_injective_isOpenMap
      (hr.comp continuous_subtype_val) ?_ (ho.comp hAo.isOpenMap_subtype_val)⟩
    intro y z hyz
    have he : f y.val.val = f z.val.val := congrArg Subtype.val hyz
    exact Subtype.ext (Subtype.ext ((hA y.property).symm.trans
      ((congrArg g he).trans (hA z.property))))
  apply isCoveringMap_iff_isCoveringMapOn_univ.mpr
  apply hp.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
  · intro y _
    apply (hp.isCompact_preimage isCompact_singleton).finite
    refine IsDiscrete.of_openPartialHomeomorph r subset_rfl fun x _ => ?_
    obtain ⟨φ,hφ,he⟩ := hloc x
    exact ⟨φ,hφ,he.symm⟩
  · exact fun x _ => hloc x

end Covering


open EAC21.Separating

def principal (D : MvPolynomial σ ℂ) : Set (Aff σ) := {x | eval x D ≠ 0}

theorem principal_open (D : MvPolynomial σ ℂ) : IsOpen (principal D) :=
  isOpen_ne_fun (continuous_iff_continuousAt.mpr
    fun z => (analyticAt_eval_base D z).continuousAt) continuous_const

theorem locus_closed (p : Ideal (MvPolynomial σ ℂ)) : IsClosed (zeroLocus ℂ p) := by
  have he : zeroLocus ℂ p = ⋂ P ∈ (p : Set (MvPolynomial σ ℂ)), {z | eval z P = 0} := by
    ext z
    simp only [mem_iInter, mem_ofPred_eq, SetLike.mem_coe, ← aeval_eq_eval]
    rfl
  rw [he]
  exact isClosed_biInter fun P _ => isClosed_eq
    (continuous_iff_continuousAt.mpr fun z => (analyticAt_eval_base P z).continuousAt)
    continuous_const

variable {p : Ideal (MvPolynomial σ ℂ)} {F : Family p} {Q : MvPolynomial σ ℂ}

theorem Projection.compact (H : Projection F Q) (K : Set (Aff F.free))
    (hu : K ⊆ principal H.D) (hK : IsCompact K) :
    IsCompact (zeroLocus ℂ p ∩ F.project ⁻¹' K) := by
  obtain ⟨d,hd⟩ := H.bounded
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn continuous_id.continuousOn
  have hi : ContinuousOn (fun x => (eval x H.D)⁻¹) K :=
    fun x hx => ((analyticAt_eval_base H.D x).continuousAt.inv₀ (hu hx)).continuousWithinAt
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hi
  let R := max 2 (max C B)
  apply (isCompact_closedBall (0 : Aff σ) (R ^ d)).of_isClosed_subset
    ((locus_closed p).inter (hK.isClosed.preimage F.project.continuous))
  intro w hw
  rw [Metric.mem_closedBall,dist_zero_right]
  exact hd R (le_max_left _ _) w ⟨hw.1,
    (hC _ hw.2).trans ((le_max_left _ _).trans (le_max_right _ _)),hu hw.2,
    (hB _ hw.2).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

end SEAC.Dom
