import SEAC.RelAdjoin

/-!
# Encoding finite transcendence degree by a finite complex parameter set
-/

noncomputable section
namespace SEAC.Rel
open Set Module Cardinal
open scoped Classical

theorem finite_parameters (F : IntermediateField ℚ ℂ) [FinTrdeg ℚ F] :
    ∃ S : Set ℂ, S.Finite ∧ S ⊆ F ∧ F ≤ closed (IntermediateField.adjoin ℚ S) := by
  obtain ⟨s, hs⟩ := exists_finset_isTranscendenceBasis ℚ F
  let t := range (Subtype.val : s → F)
  let B := IntermediateField.adjoin ℚ t
  let S : Set ℂ := Subtype.val '' t
  let E := IntermediateField.adjoin ℚ S
  have hB : Algebra.IsAlgebraic B F := hs.isAlgebraic_field
  have hE : IntermediateField.lift B = E := IntermediateField.lift_adjoin ℚ F _
  let i : B →ₐ[ℚ] ℂ := F.val.comp B.val
  have hi (b : B) : i b ∈ E := by
    rw [← hE]
    exact ⟨b.val, b.property, rfl⟩
  let abc : Algebra B ℂ := i.toAlgebra
  let ibfc : IsScalarTower B F ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let abe : Algebra B E := (i.codRestrict E.toSubalgebra hi).toAlgebra
  let ibec : IsScalarTower B E ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  refine ⟨S, (finite_range _).image _, ?_, ?_⟩
  · rintro _ ⟨x,_,rfl⟩
    exact x.property
  · intro x hx
    have h : IsAlgebraic B (⟨x,hx⟩ : F) := Algebra.IsAlgebraic.isAlgebraic _
    have hx' : IsAlgebraic B x := @IsAlgebraic.algebraMap B F ℂ _ _ _ abc _ _ ibfc ⟨x,hx⟩ h
    exact mem_closed.mpr (@IsAlgebraic.tower_top B E ℂ _ _ _ abe _ abc ibec x hx')

end SEAC.Rel
