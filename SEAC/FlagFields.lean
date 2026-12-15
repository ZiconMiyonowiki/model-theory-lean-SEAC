import SEAC.FlagDefs
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-!
# Relative transcendence degrees in a fixed ambient field
-/

noncomputable section
namespace SEAC.Flag
open Set Cardinal IntermediateField
open scoped Classical

def enlarge (K : Base) (S : Set ℂ) : Base :=
  (adjoin K S).restrictScalars ℚ

variable {K : Base} {S T : Set ℂ}

theorem le_enlarge (K : Base) (S : Set ℂ) : K ≤ enlarge K S :=
  fun x hx => (adjoin K S).algebraMap_mem ⟨x,hx⟩

theorem subset_enlarge (K : Base) (S : Set ℂ) : S ⊆ enlarge K S :=
  subset_adjoin K S

theorem FiniteBase.enlarge {K : Base} (hK : FiniteBase K) {S : Set ℂ} (hS : td K S < ℵ₀) :
    FiniteBase (SEAC.Flag.enlarge K S) := by
  change Algebra.trdeg ℚ (adjoin K S) < ℵ₀
  rw [← trdeg_add_eq ℚ K]
  exact add_lt_aleph0 hK hS

theorem td_tower (K : Base) (S T : Set ℂ) :
    td K (S ∪ T) = td K S + td (enlarge K S) T := by
  change Algebra.trdeg K (adjoin K (S ∪ T)) =
    Algebra.trdeg K (adjoin K S) + Algebra.trdeg (adjoin K S) (adjoin (adjoin K S) T)
  rw [← adjoin_adjoin_left,trdeg_add_eq]
  rfl

theorem td_le (h : S ⊆ adjoin K T) : td K S ≤ td K T := by
  let f := IntermediateField.inclusion (adjoin_le_iff.mpr h)
  exact trdeg_le_of_injective f f.injective

theorem td_mono (h : S ⊆ T) : td K S ≤ td K T :=
  td_le (h.trans (subset_adjoin _ _))

theorem td_le_alg (h : ∀ z ∈ S, IsAlgebraic (adjoin K T) z) :
    td K S ≤ td K T := by
  let F := adjoin K T
  let L := algebraicClosure F ℂ
  have hs : adjoin K S ≤ L.restrictScalars K :=
    adjoin_le_iff.mpr fun z hz => mem_algebraicClosure_iff.mpr (h z hz)
  have he : Algebra.trdeg K L = td K T := by
    rw [← trdeg_add_eq K F,
      trdeg_eq_zero_iff.mpr (inferInstance : Algebra.IsAlgebraic F L),add_zero]
    rfl
  rw [← he]
  exact trdeg_le_of_injective (IntermediateField.inclusion hs) (IntermediateField.inclusion hs).injective

theorem td_eq_zero (h : ∀ z ∈ S, IsAlgebraic K z) : td K S = 0 := by
  have hs : adjoin K S ≤ algebraicClosure K ℂ :=
    adjoin_le_iff.mpr fun z hz => mem_algebraicClosure_iff.mpr (h z hz)
  exact le_zero_iff.mp ((trdeg_le_of_injective (IntermediateField.inclusion hs)
    (IntermediateField.inclusion hs).injective).trans (trdeg_eq_zero_iff.mpr (by infer_instance)).le)

theorem td_nonzero {x : ℂ} (hx : x ∈ S) (ht : Transcendental K x) :
    td K S ≠ 0 := by
  intro h
  have ha : Algebra.IsAlgebraic K (adjoin K S) := trdeg_eq_zero_iff.mp h
  exact ht ((ha.isAlgebraic (⟨x,subset_adjoin _ _ hx⟩ : adjoin K S)).algHom (adjoin K S).val)

theorem td_le_mk (K : Base) (S : Set ℂ) : td K S ≤ #S := by
  let L := adjoin K S
  let T : Set L := {x | x.val ∈ S}
  have him : (Subtype.val : L → ℂ) '' T = S := by
    ext x
    exact ⟨fun ⟨_,hy,he⟩ => he ▸ hy, fun hx => ⟨⟨x,subset_adjoin _ _ hx⟩,hx,rfl⟩⟩
  have htop : adjoin K T = ⊤ := by
    apply lift_injective L
    rw [lift_adjoin,him,lift_top]
  have ha : Algebra.IsAlgebraic (Algebra.adjoin K T) L := by
    rw [← isAlgebraic_adjoin_iff_top,htop]
    infer_instance
  apply (Algebra.IsAlgebraic.trdeg_le_cardinalMk K T).trans
  rw [← him]
  exact (Cardinal.mk_image_eq_of_injOn _ T Subtype.val_injective.injOn).ge

theorem td_range_le (K : Base) {ι : Type} [Fintype ι] (v : ι → ℂ) :
    td K (range v) ≤ Fintype.card ι :=
  (td_le_mk K _).trans ((mk_range_le.trans_eq (mk_fintype ι)))

theorem td_singleton (K : Base) (x : ℂ) : td K {x} ≤ 1 := by
  simpa using td_le_mk K {x}

theorem td_decrease_aux (K : Base) (F : IntermediateField K ℂ) (T : Set ℂ) :
    Algebra.trdeg F (adjoin F T) ≤ td K T := by
  let L := adjoin F T
  let A : Set L := {x | x.val ∈ T}
  have him : (Subtype.val : L → ℂ) '' A = T := by
    ext x
    exact ⟨fun ⟨_,hy,he⟩ => he ▸ hy,fun hx => ⟨⟨x,subset_adjoin _ _ hx⟩,hx,rfl⟩⟩
  have htop : adjoin F A = ⊤ := by
    apply lift_injective L
    rw [lift_adjoin,him,lift_top]
  have ha : Algebra.IsAlgebraic (Algebra.adjoin F A) L := by
    rw [← isAlgebraic_adjoin_iff_top,htop]
    infer_instance
  have : FaithfulSMul F L := ⟨fun {x y} e => by
    have hm := e (1 : L)
    rw [Algebra.smul_def,Algebra.smul_def,mul_one,mul_one] at hm
    exact (algebraMap F L).injective hm⟩
  obtain ⟨a,has,hb⟩ := exists_isTranscendenceBasis_subset (R := F) A
  let v : a → adjoin K T := fun x => ⟨x.val.val, subset_adjoin _ _ (has x.property)⟩
  have hi : AlgebraicIndependent K v := by
    apply AlgebraicIndependent.of_comp (adjoin K T).val
    exact (hb.1.map' (f := L.val) L.val.injective).restrictScalars
      (FaithfulSMul.algebraMap_injective K F)
  change Algebra.trdeg F L ≤ _
  rw [← hb.cardinalMk_eq_trdeg]
  exact hi.cardinalMk_le_trdeg

theorem td_decrease (K : Base) (S T : Set ℂ) :
    td (enlarge K S) T ≤ td K T :=
  td_decrease_aux K (adjoin K S) T

end SEAC.Flag
