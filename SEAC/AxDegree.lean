import EAC21.ArcBadDegree
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Transcendence degrees in the enlarged field of constants
-/

noncomputable section
namespace SEAC.Ax
open Set Cardinal Module Submodule
open EAC21.Arc
open scoped Classical
open IntermediateField

variable {K C E F ι : Type} [Field K] [Field C] [Field E] [Field F]
    [Algebra K E] [Algebra K F] {S T : Set E}

def deg (K : Type) [Field K] [Algebra K E] (S : Set E) : Cardinal :=
  Algebra.trdeg K (adjoin K S)

theorem deg_le (h : S ⊆ adjoin K T) : deg K S ≤ deg K T := by
  let f := IntermediateField.inclusion (adjoin_le_iff.mpr h)
  exact trdeg_le_of_injective f f.injective

theorem deg_mono (K : Type) [Field K] [Algebra K E] (h : S ⊆ T) : deg K S ≤ deg K T :=
  deg_le (h.trans (subset_adjoin _ _))

theorem deg_map (f : E →ₐ[K] F) (S : Set E) : deg K (f '' S) = deg K S := by
  unfold deg
  rw [← adjoin_map]
  exact ((adjoin K S).equivMap f).trdeg_eq.symm

theorem deg_range_le (K : Type) [Field K] [Algebra K E] [Fintype ι] (x : ι → E) :
    deg K (range x) ≤ Fintype.card ι := by
  obtain ⟨s,i,hi,he⟩ := basis_from_generators K x
  exact he.symm.le.trans ((mk_le_of_injective (Function.Injective.of_comp hi.injective)).trans_eq
    (mk_fintype ι))

theorem deg_tower (K : Type) [Field K] [Algebra K E] (S T : Set E) :
    deg K (S ∪ T) = deg K S + deg (adjoin K S) T := by
  unfold deg
  rw [← adjoin_adjoin_left,trdeg_add_eq]
  rfl

theorem deg_anti (K C : Type) [Field K] [Field C] [Algebra K E]
    [Algebra K C] [Algebra C E] [IsScalarTower K C E] (S : Set E) :
    deg C S ≤ deg K S := by
  let x : S → E := Subtype.val
  have hx : range x = S := Subtype.range_coe
  obtain ⟨s,i,hi,he⟩ := basis_from_generators C x
  have he' : #s = deg C S := he.trans (congrArg (deg C) hx)
  let y : s → adjoin K S := fun a => ⟨x (i a),subset_adjoin _ _ (i a).property⟩
  have hi' : AlgebraicIndependent K y :=
    AlgebraicIndependent.of_comp (adjoin K S).val (hi.restrictScalars
      (FaithfulSMul.algebraMap_injective K C))
  exact he'.symm.le.trans hi'.cardinalMk_le_trdeg

theorem deg_exchange (C : Type) [Field C] [Algebra K C] [Algebra C E] [IsScalarTower K C E]
    (h : S ⊆ adjoin K T) : deg C T + deg K S ≤ deg K T + deg C S := by
  let P := adjoin K S
  let Q := adjoin C S
  have hp : P ≤ Q.restrictScalars K := adjoin_le_iff.mpr (subset_adjoin _ _)
  let : Algebra P Q := (IntermediateField.inclusion hp).toAlgebra
  have : IsScalarTower P Q E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have ht : deg K (S ∪ T) ≤ deg K T :=
    deg_le (union_subset h (subset_adjoin _ _))
  calc
    _ ≤ deg C (S ∪ T) + deg K S := add_le_add (deg_mono _ subset_union_right) le_rfl
    _ ≤ deg C S + deg P T + deg K S := by
      rw [deg_tower]
      exact add_le_add (add_le_add le_rfl (deg_anti P Q _)) le_rfl
    _ = deg K (S ∪ T) + deg C S := by
      rw [deg_tower]
      unfold P
      ac_rfl
    _ ≤ _ := add_le_add ht le_rfl

end SEAC.Ax
