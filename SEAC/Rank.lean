import SEAC.Dimension
import EAC21.ArcBadDegree
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Transcendence ranks of finite configurations

All projections, including the countable collection of integral row spaces,
will be computed at the same generic tuple. The key observation is that if
enlarging the constants preserves the rank of a tuple, it preserves the
rank of every configuration in its field of definition.
-/

noncomputable section
namespace SEAC.Geo
open Cardinal IntermediateField

variable {Ω : Type} [Field Ω] [CharZero Ω]

abbrev Base (Ω : Type) [Field Ω] [CharZero Ω] := IntermediateField ℚ Ω

def td (K : Base Ω) (S : Set Ω) : Cardinal :=
  Algebra.trdeg K (adjoin K S)

def extend (K : Base Ω) (S : Set Ω) : Base Ω :=
  (adjoin K S).restrictScalars ℚ

variable {K L : Base Ω} {S T : Set Ω}

theorem extend_def (K : Base Ω) (S : Set Ω) :
    extend K S = K ⊔ adjoin ℚ S := restrictScalars_adjoin_eq_sup _ _ _

theorem le_extend (K : Base Ω) (S : Set Ω) : K ≤ extend K S := by
  rw [extend_def]; exact le_sup_left

theorem subset_extend (K : Base Ω) (S : Set Ω) : S ⊆ extend K S :=
  subset_adjoin K S

theorem extend_mono (h : K ≤ L) (h' : S ⊆ T) : extend K S ≤ extend L T := by
  rw [extend_def, extend_def]
  exact sup_le_sup h (adjoin_le_iff.mpr (h'.trans (subset_adjoin ℚ T)))

theorem td_mono (h : S ⊆ T) : td K S ≤ td K T := by
  have ha : adjoin K S ≤ adjoin K T := adjoin_le_iff.mpr (h.trans (subset_adjoin K T))
  exact trdeg_le_of_injective (inclusion ha) (inclusion ha).injective

theorem td_le_of_mem (h : T ⊆ extend K S) : td K T ≤ td K S := by
  have ha : adjoin K T ≤ adjoin K S := adjoin_le_iff.mpr h
  exact trdeg_le_of_injective (inclusion ha) (inclusion ha).injective

theorem td_anti (h : K ≤ L) (S : Set Ω) : td L S ≤ td K S := by
  let : Algebra K L := (inclusion h).toAlgebra
  have : IsScalarTower K L Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let x : S → Ω := Subtype.val
  have hx : Set.range x = S := Subtype.range_coe
  obtain ⟨s,i,hi,he⟩ := EAC21.Arc.basis_from_generators L x
  have he' : #s = td L S := he.trans (congrArg (td L) hx)
  let y : s → adjoin K S := fun a => ⟨x (i a), subset_adjoin K S (i a).2⟩
  have h' : AlgebraicIndependent K y :=
    AlgebraicIndependent.of_comp (adjoin K S).val (hi.restrictScalars
      (show Function.Injective (algebraMap K L) from (inclusion h).injective))
  exact he'.symm.le.trans h'.cardinalMk_le_trdeg

set_option synthInstance.maxHeartbeats 150000 in
theorem td_union (K : Base Ω) (S T : Set Ω) :
    td K (S ∪ T) = td K S + td (extend K S) T := by
  unfold td
  have e : adjoin K (S ∪ T) = (adjoin (adjoin K S) T).restrictScalars K := by
    rw [adjoin_union, restrictScalars_adjoin_eq_sup]
  rw [e]
  exact (trdeg_add_eq K (adjoin K S) (A := adjoin (adjoin K S) T)).symm

theorem td_preserved (h : K ≤ L) (ht : T ⊆ extend K S)
    (hf : td K S < ℵ₀) (he : td K S = td L S) : td K T = td L T := by
  have h₁ : td K (T ∪ S) = td K S :=
    (td_le_of_mem (Set.union_subset ht (subset_extend _ _))).antisymm
      (td_mono Set.subset_union_right)
  have h₂ : td L (T ∪ S) = td L S :=
    (td_le_of_mem (Set.union_subset (ht.trans (show (extend K S : Set Ω) ⊆ extend L S from
      extend_mono h (Set.Subset.refl _))) (subset_extend _ _))).antisymm
      (td_mono Set.subset_union_right)
  rw [td_union] at h₁ h₂
  have hfin := (Cardinal.add_lt_aleph0_iff.mp (h₁.symm ▸ hf :
    td K T + td (extend K T) S < ℵ₀)).2
  apply le_antisymm _ (td_anti h T)
  apply (Cardinal.add_le_add_iff_of_lt_aleph0 hfin).mp
  rw [h₁, he, ← h₂]
  exact add_le_add le_rfl (td_anti (extend_mono h (Set.Subset.refl _)) _)

/-- The rank depends only on the algebraic relations between the entries. -/
theorem td_congr {Ω' : Type} [Field Ω'] [CharZero Ω'] {ι : Type}
    {K : Base Ω} {L : Base Ω'} {x : ι → Ω} {y : ι → Ω'}
    (h : ∀ (α : Type) (i : α → ι),
      AlgebraicIndependent K (x ∘ i) ↔ AlgebraicIndependent L (y ∘ i)) :
    td K (Set.range x) = td L (Set.range y) := by
  apply le_antisymm
  · obtain ⟨s,i,hi,he⟩ := EAC21.Arc.basis_from_generators K x
    let z : s → adjoin L (Set.range y) := fun a => ⟨y (i a), subset_adjoin _ _ ⟨_, rfl⟩⟩
    have h' : AlgebraicIndependent L z :=
      AlgebraicIndependent.of_comp (adjoin L (Set.range y)).val ((h _ i).mp hi)
    exact he.symm.le.trans h'.cardinalMk_le_trdeg
  · obtain ⟨s,i,hi,he⟩ := EAC21.Arc.basis_from_generators L y
    let z : s → adjoin K (Set.range x) := fun a => ⟨x (i a), subset_adjoin _ _ ⟨_, rfl⟩⟩
    have h' : AlgebraicIndependent K z :=
      AlgebraicIndependent.of_comp (adjoin K (Set.range x)).val ((h _ i).mpr hi)
    exact he.symm.le.trans h'.cardinalMk_le_trdeg

theorem td_map {Ω' : Type} [Field Ω'] [CharZero Ω'] (K : Base Ω) (S : Set Ω)
    (f : Ω →ₐ[ℚ] Ω') :
    td (K.map f) (f '' S) = td K S := by
  have he : Set.range (f ∘ (Subtype.val : S → Ω)) = f '' S := by
    rw [Set.range_comp, Subtype.range_coe]
  rw [← he]
  conv_rhs => arg 2; rw [← (Subtype.range_coe (s := S))]
  refine td_congr (x := f ∘ (Subtype.val : S → Ω)) (y := Subtype.val) ?_
  intro α i
  exact algebraicIndependent_ringHom_iff_of_comp_eq (K.equivMap f) f f.injective
    (by ext; rfl)

theorem td_finite (K : Base Ω) {S : Set Ω} (hs : S.Finite) : td K S < ℵ₀ := by
  have : (adjoin K S).FG := ⟨hs.toFinset, by rw [Set.Finite.coe_toFinset]⟩
  have := IntermediateField.essFiniteType_iff.mpr this
  exact trdeg_lt_aleph0 _ _

end SEAC.Geo
