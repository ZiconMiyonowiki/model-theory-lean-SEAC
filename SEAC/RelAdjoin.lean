import SEAC.RelFields

/-!
# Counting independent coordinates in intermediate fields

Pass to a subfamily of the generators forming a transcendence basis.
This also gives antitonicity in the ground field without assuming its
transcendence degree is finite.
-/

noncomputable section
namespace SEAC.Rel
open Set Module Cardinal
open scoped Classical

variable (k : Type) [Field k] [Algebra k ℂ] {ι : Type}

def coords (x : ι → ℂ) : ι → IntermediateField.adjoin k (range x) :=
  fun i => ⟨x i, IntermediateField.subset_adjoin k (range x) (mem_range_self i)⟩

theorem coords_generate (x : ι → ℂ) :
    IntermediateField.adjoin k (range (coords k x)) = ⊤ := by
  apply IntermediateField.lift_injective (IntermediateField.adjoin k (range x))
  rw [IntermediateField.lift_top, IntermediateField.lift_adjoin, ← range_comp]
  rfl

theorem coords_algebraic (x : ι → ℂ) :
    Algebra.IsAlgebraic (Algebra.adjoin k (range (coords k x)))
      (IntermediateField.adjoin k (range x)) := by
  apply IntermediateField.isAlgebraic_adjoin_iff_top.mp
  rw [coords_generate]
  infer_instance

set_option maxHeartbeats 500000 in
theorem independent_of_trdeg [Finite ι] (x : ι → ℂ)
    (h : #ι ≤ Algebra.trdeg k (IntermediateField.adjoin k (range x))) :
    AlgebraicIndependent k x := by
  have := coords_algebraic k x
  have ht := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite k (coords k x) h
  let L := IntermediateField.adjoin k (range x)
  change AlgebraicIndependent k (L.val ∘ coords k x)
  exact (AlgHom.algebraicIndependent_iff (x := coords k x) L.val L.val.injective).mpr ht.1

theorem trdeg_adjoin_antitone {F L : IntermediateField ℚ ℂ} (h : F ≤ L) (s : Set ℂ) :
    Algebra.trdeg L (IntermediateField.adjoin L s) ≤
      Algebra.trdeg F (IntermediateField.adjoin F s) := by
  let : Algebra F L := (IntermediateField.inclusion h).toAlgebra
  let : IsScalarTower F L ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let x : s → ℂ := Subtype.val
  have he : range x = s := Subtype.range_coe
  rw [← he]
  let U := IntermediateField.adjoin L (range x)
  let V := IntermediateField.adjoin F (range x)
  have := coords_algebraic L x
  obtain ⟨t,ht,htb⟩ := exists_isTranscendenceBasis_subset (R := L) (range (coords L x))
  have ht₁ : AlgebraicIndependent L (U.val ∘ (Subtype.val : t → U)) :=
    (AlgHom.algebraicIndependent_iff U.val U.val.injective).mpr htb.1
  have ht₂ : AlgebraicIndependent F (U.val ∘ (Subtype.val : t → U)) :=
    ht₁.restrictScalars (algebraMap F L).injective
  have hmem (i : t) : U.val i.val ∈ V := by
    obtain ⟨j,hj⟩ := ht i.property
    rw [← hj]
    exact (coords F x j).property
  let y : t → V := fun i => ⟨U.val i.val,hmem i⟩
  have ht₃ : AlgebraicIndependent F y :=
    (AlgHom.algebraicIndependent_iff V.val V.val.injective).mp ht₂
  exact htb.cardinalMk_eq_trdeg.ge.trans ht₃.cardinalMk_le_trdeg

end SEAC.Rel
