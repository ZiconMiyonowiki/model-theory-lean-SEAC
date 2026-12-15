import SEAC.FlagImage

/-!
# Galois transport of all row conditions at once
-/

noncomputable section
namespace SEAC.Flag
open Set Cardinal
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ]

open IntermediateField

variable {K : Base} {σ : ℂ ≃+* ℂ} {X Y : ι → ℂ}

def Fixes.asAlg (h : Fixes σ K) : ℂ ≃ₐ[K] ℂ where
  toRingEquiv := σ
  commutes' x := h _ x.property

theorem Fixes.td_image (h : Fixes σ K) (S : Set ℂ) : td K (σ '' S) = td K S := by
  let f := h.asAlg.toAlgHom
  change Algebra.trdeg K (adjoin K (f '' S)) = _
  rw [← adjoin_map]
  exact ((adjoin K S).equivMap f).trdeg_eq.symm

theorem Fixes.transcendental (h : Fixes σ K) {x : ℂ} (hx : Transcendental K x) :
    Transcendental K (σ x) := by
  intro e
  apply hx
  have he : IsAlgebraic K (σ.symm (σ x)) := e.algHom h.asAlg.symm.toAlgHom
  rwa [RingEquiv.symm_apply_apply] at he

theorem Fixes.comp {ρ : ℂ ≃+* ℂ} (h : Fixes σ K) (h' : Fixes ρ K) :
    Fixes (σ.trans ρ) K := fun t ht => by
  rw [RingEquiv.trans_apply,h t ht,h' t ht]

theorem Fixes.small {L : Base} (h : Fixes σ L) (he : K ≤ L) : Fixes σ K :=
  fun t ht => h t (he ht)

theorem Fixes.dim_image (h : Fixes σ K) (X Y : ι → ℂ) (U : Lattice ι) :
    dim K (σ ∘ X) (σ ∘ Y) U = dim K X Y U := by
  unfold dim
  rw [← h.td_image (values X Y U)]
  unfold values
  rw [image_union,image_image,image_image]
  simp_rw [← rowAdd_map,← rowMul_map]

omit [Fintype ι] in
theorem Fixes.adim_image (h : Fixes σ K) (X : ι → ℂ) :
    adim K (σ ∘ X) = adim K X := by
  rw [adim,range_comp,h.td_image]
  rfl

theorem Free.map (hf : Free K X Y) (h : Fixes σ K) :
    Free K (σ ∘ X) (σ ∘ Y) := by
  intro u hu
  rw [rowAdd_map,rowMul_map]
  exact ⟨h.transcendental (hf u hu).1,h.transcendental (hf u hu).2⟩

theorem Rotund.map (hr : Rotund K X Y) (h : Fixes σ K) :
    Rotund K (σ ∘ X) (σ ∘ Y) := by
  intro U hu
  rw [h.dim_image]
  exact hr U hu

theorem Adjacent.map {U V : Lattice ι} (ha : Adjacent K X Y U V) (h : Fixes σ K) :
    Adjacent K (σ ∘ X) (σ ∘ Y) U V := by
  unfold Adjacent Critical
  simp_rw [h.dim_image]
  exact ha

theorem Realized.persist {U : Lattice ι} (h : Realized X Y U)
    (he : Fixes σ (enlarge K (values X Y U))) : Realized (σ ∘ X) (σ ∘ Y) U := by
  intro u hu
  have e := subset_enlarge K (values X Y U)
  rw [rowMul_map,rowAdd_map,he _ (e (.inr ⟨_,hu,rfl⟩)),
    he _ (e (.inl ⟨_,hu,rfl⟩)),h u hu]

end SEAC.Flag
