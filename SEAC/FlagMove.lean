import SEAC.FlagKernel
import SEAC.Rank

/-!
# Moving arbitrary generic tuples over larger coefficient fields

Moving a transcendence basis suffices. Once the total dimension is
preserved, every set from the generated field retains its dimension.
-/

noncomputable section
namespace SEAC.Flag
open Set Cardinal IntermediateField
open scoped Classical

variable {ι : Type} {K L : Base} {X Y : ι → ℂ}

theorem FiniteBase.mono (hL : FiniteBase L) (hKL : K ≤ L) : FiniteBase K :=
  (trdeg_le_of_injective (IntermediateField.inclusion hKL) (IntermediateField.inclusion hKL).injective).trans_lt hL

theorem independent_complex (hL : FiniteBase L) (hs : #ι < ℵ₀) :
    ∃ y : ι → ℂ, AlgebraicIndependent L y := by
  obtain ⟨v,hv⟩ := exists_isTranscendenceBasis L ℂ
  have he := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hv
    (SEAC.Geo.countable_base _ hL) SEAC.Geo.big_complex
  obtain ⟨e⟩ := (Cardinal.le_def ι v).mp ((hs.trans SEAC.Geo.big_complex).le.trans_eq he)
  exact ⟨_,hv.1.comp e e.injective⟩

theorem move_generic_of_finite (hKL : K ≤ L) (hL : FiniteBase L) (x : ι → ℂ)
    (hf : td K (range x) < ℵ₀) :
    ∃ σ : ℂ ≃+* ℂ, Fixes σ K ∧ td L (range (σ ∘ x)) = td K (range x) := by
  obtain ⟨s,i,hi,he⟩ := EAC21.Arc.basis_from_generators K x
  have hs : #s < ℵ₀ := he.trans_lt hf
  obtain ⟨y,hy⟩ := independent_complex hL hs
  let : Algebra K L := (IntermediateField.inclusion hKL).toAlgebra
  have : IsScalarTower K L ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hy' : AlgebraicIndependent K y :=
    hy.restrictScalars (show Function.Injective (algebraMap K L) from (IntermediateField.inclusion hKL).injective)
  have hfin : td K (range (x ∘ i)) < ℵ₀ :=
    ((td_le_mk K _).trans mk_range_le).trans_lt hs
  obtain ⟨σ,hσ,h⟩ := sameKernel_orbit_of_finite (y := y) (hL.mono hKL) hfin
    (((RingHom.injective_iff_ker_eq_bot _).mp hi).trans ((RingHom.injective_iff_ker_eq_bot _).mp hy').symm)
  have hy'' (j : s) : y j ∈ adjoin L (range (σ ∘ x)) :=
    subset_adjoin _ _ ⟨i j,congrFun h j⟩
  let w : s → adjoin L (range (σ ∘ x)) := fun j => ⟨y j,hy'' j⟩
  have hw : AlgebraicIndependent L w := AlgebraicIndependent.of_comp (adjoin L _).val hy
  have eq : td K (range (σ ∘ x)) = td K (range x) := by rw [range_comp,hσ.td_image]
  exact ⟨σ,hσ,le_antisymm ((SEAC.Geo.td_anti hKL _).trans_eq eq)
    (he.symm.le.trans hw.cardinalMk_le_trdeg)⟩

theorem move_generic [Fintype ι] (hKL : K ≤ L) (hL : FiniteBase L) (x : ι → ℂ) :
    ∃ σ : ℂ ≃+* ℂ, Fixes σ K ∧ td L (range (σ ∘ x)) = td K (range x) :=
  move_generic_of_finite hKL hL x ((td_range_le K x).trans_lt natCast_lt_aleph0)

end SEAC.Flag
