import EAC21.ArcBadDegree
import Mathlib.FieldTheory.FinTrdeg
import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.SetTheory.Cardinal.Arithmetic
/-!
# Base change without loss of transcendence degree

If extending from K to C preserves the transcendence degree of a finite
tuple x, then an independent family in C stays independent over K(x).
-/

noncomputable section
namespace SEAC.Geo
open Cardinal Set IntermediateField

variable {K C E : Type} [Field K] [Field C] [Field E]
  [Algebra K C] [Algebra C E] [Algebra K E] [IsScalarTower K C E]
  {α β : Type}

set_option maxHeartbeats 600000 in
theorem independent_from_card [Finite α] (x : α → E)
    (h : #α ≤ Algebra.trdeg K (adjoin K (range x))) : AlgebraicIndependent K x := by
  let F := adjoin K (range x)
  let v : α → F := fun i => ⟨x i,subset_adjoin _ _ (mem_range_self i)⟩
  have hv : adjoin K (range v) = ⊤ := by
    apply lift_injective F
    rw [lift_top,lift_adjoin,← range_comp]
    rfl
  have : Algebra.IsAlgebraic (Algebra.adjoin K (range v)) F := by
    apply isAlgebraic_adjoin_iff_top.mp
    rw [hv]
    infer_instance
  have ht := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite K v h
  exact (AlgHom.algebraicIndependent_iff (x := v) F.val F.val.injective).mpr ht.1

set_option maxHeartbeats 800000 in
theorem extend_independent_finite [Finite α] [Finite β] (x : α → E)
    (h : Algebra.trdeg K (adjoin K (range x)) = Algebra.trdeg C (adjoin C (range x)))
    {t : β → C} (ht : AlgebraicIndependent K t) :
    AlgebraicIndependent (adjoin K (range x)) (algebraMap C E ∘ t) := by
  let F := adjoin K (range x)
  let w := algebraMap C E ∘ t
  let L := adjoin F (range w)
  have hf : Algebra.trdeg K F < ℵ₀ := by
    have : F.FG := ⟨(finite_range x).toFinset,by rw [Set.Finite.coe_toFinset]⟩
    have := IntermediateField.essFiniteType_iff.mpr this
    exact trdeg_lt_aleph0 K F
  obtain ⟨s,i,hi,he⟩ := EAC21.Arc.basis_from_generators C x
  have hh := ht.sumElim_comp hi
  have hm (j : s ⊕ β) : Sum.elim (x ∘ i) w j ∈ L := by
    cases j with
    | inl a => exact L.algebraMap_mem (⟨x (i a),subset_adjoin _ _ (mem_range_self _)⟩ : F)
    | inr a => exact subset_adjoin _ _ (mem_range_self a)
  let z : s ⊕ β → L := fun j => ⟨_,hm j⟩
  have hz : AlgebraicIndependent K z :=
    AlgebraicIndependent.of_comp (L.val.restrictScalars K) hh
  have hb := hz.cardinalMk_le_trdeg
  have ha := trdeg_add_eq K F (A := L)
  rw [Cardinal.mk_sum,lift_id,lift_id,he,← h,← ha,add_comm,add_comm (Algebra.trdeg K F)] at hb
  apply independent_from_card
  exact (Cardinal.add_le_add_iff_of_lt_aleph0 hf).mp hb

theorem extend_independent [Finite α] (x : α → E)
    (h : Algebra.trdeg K (adjoin K (range x)) = Algebra.trdeg C (adjoin C (range x)))
    {t : β → C} (ht : AlgebraicIndependent K t) :
    AlgebraicIndependent (adjoin K (range x)) (algebraMap C E ∘ t) := by
  apply algebraicIndependent_of_finite_type
  intro s hs
  have : Finite s := hs
  exact extend_independent_finite x h (ht.comp (fun a : s => a.val) Subtype.val_injective)

end SEAC.Geo
