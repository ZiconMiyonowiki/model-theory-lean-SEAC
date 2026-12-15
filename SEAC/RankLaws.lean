import SEAC.Rank
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.Algebra.Algebra.Hom.Rat

/-!
# Algebraicity, rank, and changing the field of parameters
-/

noncomputable section
namespace SEAC.Geo
open Cardinal IntermediateField

variable {ι : Type} {K L : Base ℂ} {S T : Set ℂ} {c : ℂ}

set_option synthInstance.maxHeartbeats 160000 in
theorem extend_finite (hk : Algebra.trdeg ℚ K < ℵ₀) (h : S.Finite) :
    Algebra.trdeg ℚ (extend K S) < ℵ₀ := by
  change Algebra.trdeg ℚ (adjoin K S) < ℵ₀
  rw [← trdeg_add_eq ℚ K (A := adjoin K S)]
  exact add_lt_aleph0_iff.mpr ⟨hk, td_finite K h⟩

theorem td_zero_iff : td K S = 0 ↔ ∀ x ∈ S, IsAlgebraic K x := by
  rw [td, trdeg_eq_zero_iff, IntermediateField.isAlgebraic_adjoin_iff_isAlgebraic]

theorem td_single_zero : td K {c} = 0 ↔ IsAlgebraic K c := by
  rw [td_zero_iff, Set.forall_mem_singleton]

theorem td_bound (K : Base ℂ) (x : ι → ℂ) : td K (Set.range x) ≤ #ι := by
  obtain ⟨s,i,hi,he⟩ := EAC21.Arc.basis_from_generators K x
  exact he.symm.le.trans (mk_le_of_injective (Function.Injective.of_comp hi.injective))

theorem td_single_one (h : Transcendental K c) : td K {c} = 1 := by
  have he : Set.range (fun _ : Unit => c) = {c} := Set.range_const
  apply le_antisymm
  · simpa only [he, mk_unit] using td_bound K (fun _ : Unit => c)
  · exact Cardinal.one_le_iff_ne_zero.mpr fun hc => h (td_single_zero.mp hc)

theorem td_independent {x : ι → ℂ} (h : AlgebraicIndependent K x) :
    td K (Set.range x) = #ι := by
  rw [td, trdeg_generated, ← h.aevalEquiv.trdeg_eq]
  simp [MvPolynomial.trdeg_of_isDomain]

theorem td_supplied (h : S ⊆ extend K T) : td K (S ∪ T) = td K T :=
  (td_le_of_mem (Set.union_subset h (subset_extend _ _))).antisymm
    (td_mono Set.subset_union_right)

theorem td_commute (K : Base ℂ) (S T : Set ℂ) :
    td K S + td (extend K S) T = td K T + td (extend K T) S := by
  rw [← td_union, Set.union_comm, td_union]

theorem td_cancel {a b c : Cardinal} (h : a < ℵ₀) (e : a + b = a + c) : b = c := by
  rw [add_comm a, add_comm a] at e
  exact le_antisymm ((Cardinal.add_le_add_iff_of_lt_aleph0 h).mp e.le)
    ((Cardinal.add_le_add_iff_of_lt_aleph0 h).mp e.ge)

theorem td_fresh {l : ι → ℂ} [Finite ι]
    (h : AlgebraicIndependent (extend K S) l) :
    td (extend K (Set.range l)) S = td K S := by
  let : Algebra K (extend K S) := (inclusion (le_extend K S)).toAlgebra
  have : IsScalarTower K (extend K S) ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hk : AlgebraicIndependent K l :=
    h.restrictScalars (show Function.Injective (algebraMap K (extend K S)) from
      (inclusion (le_extend K S)).injective)
  have eq := td_commute K (Set.range l) S
  rw [td_independent h, ← td_independent hk, add_comm (td K S)] at eq
  exact td_cancel (td_finite K (Set.finite_range l)) eq

theorem extend_union (K : Base ℂ) (S T : Set ℂ) :
    extend (extend K S) T = extend K (S ∪ T) := by
  simp only [extend_def, adjoin_union, sup_assoc]

theorem map_extend (K : Base ℂ) (S : Set ℂ) (f : ℂ →ₐ[ℚ] ℂ) :
    (extend K S).map f = extend (K.map f) (f '' S) := by
  rw [extend_def, extend_def, IntermediateField.map_sup, adjoin_map]

theorem alg_map {f : ℂ →ₐ[ℚ] ℂ} (h : IsAlgebraic K c) (hf : K.map f = K) :
    IsAlgebraic K (f c) := by
  have e := td_map K {c} f
  rw [hf, Set.image_singleton, td_single_zero.mpr h] at e
  exact td_single_zero.mp e

end SEAC.Geo
