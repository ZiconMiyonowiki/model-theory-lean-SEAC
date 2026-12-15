import SEAC.Parameters
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.Algebra.Hom.Rat

/-!
# Realizing all polynomial relations of a complex locus

We first take the coordinate functions in the function field, then specialize
into ℂ by a field embedding. The latter embedding fixes prescribed parameters.
-/

noncomputable section
namespace SEAC.Geo
open Cardinal MvPolynomial

variable {ι : Type} {F : Type} [Field F] [Algebra ℂ F]

def Realizes (V : Set (ι → ℂ)) (x : ι → F) : Prop :=
  ∀ P : MvPolynomial ι ℂ, aeval x P = 0 ↔ ∀ z ∈ V, eval z P = 0

theorem Realizes.dimension [Fintype ι] {V : Set (ι → ℂ)} {x : ι → F}
    (h : Realizes V x) :
    ∃ d : ℕ, ringKrullDim (MvPolynomial ι ℂ ⧸ vanishingIdeal ℂ V) = d ∧
      Algebra.trdeg ℂ (IntermediateField.adjoin ℂ (Set.range x)) = (d : Cardinal) := by
  have e : vanishingIdeal ℂ V = RingHom.ker (aeval (R := ℂ) x) := by
    ext P
    rw [EAC21.mem_poly_ideal, RingHom.mem_ker, h]
  rw [e]
  exact tuple_dimension ℂ x

set_option maxHeartbeats 800000 in
theorem function_point [Fintype ι] {V : Set (ι → ℂ)} (h : EAC21.IrreduciblePoints V) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra ℂ L) (x : ι → L),
      Algebra.trdeg ℂ L < ℵ₀ ∧ Realizes V x := by
  let I := vanishingIdeal ℂ V
  have : I.IsPrime := EAC21.irreduciblePoints_iff.mp h
  let R := MvPolynomial ι ℂ ⧸ I
  let L := FractionRing R
  let e : R →ₐ[ℂ] L := IsScalarTower.toAlgHom ℂ R L
  let g := e.comp (Ideal.Quotient.mkₐ ℂ I)
  let x (i : ι) := g (X i)
  refine ⟨L, inferInstance, inferInstance, x, ?_, ?_⟩
  · have := IsLocalization.isAlgebraic L (nonZeroDivisors R)
    obtain ⟨d, _, hd⟩ := dimension_pair ℂ R
    rw [← trdeg_add_eq ℂ R (A := L), trdeg_eq_zero (R := R) (A := L), add_zero, hd]
    exact natCast_lt_aleph0
  · have he : aeval x = g := by ext i; simp [x]
    intro P
    rw [he, ← EAC21.mem_poly_ideal]
    change algebraMap R L (Ideal.Quotient.mk I P) = 0 ↔ P ∈ I
    rw [map_eq_zero_iff _ (IsFractionRing.injective R L), Ideal.Quotient.eq_zero_iff_mem]

/-- Coefficients of the generic point now lie in a proper copy of ℂ. -/
def constants (f : F →+* ℂ) : Base ℂ :=
  (f.comp (algebraMap ℂ F)).toRatAlgHom.fieldRange

theorem le_constants {K : Base ℂ} {f : F →+* ℂ}
    (h : ∀ c ∈ K, f (algebraMap ℂ F c) = c) : K ≤ constants f :=
  fun c hc => ⟨c,h c hc⟩

theorem constants_td (f : F →+* ℂ) (x : ι → F) :
    td (constants f) (Set.range (f ∘ x)) =
    Algebra.trdeg ℂ (IntermediateField.adjoin ℂ (Set.range x)) := by
  let e := (f.comp (algebraMap ℂ F)).toRatAlgHom.equivFieldRange
  have eq (α : Type) (i : α → ι) :
      AlgebraicIndependent (constants f) ((f ∘ x) ∘ i) ↔ AlgebraicIndependent ℂ (x ∘ i) :=
    algebraicIndependent_ringHom_iff_of_comp_eq e f f.injective (by ext; rfl)
  apply le_antisymm
  · obtain ⟨s,i,hi,he⟩ := EAC21.Arc.basis_from_generators (constants f) (f ∘ x)
    let z : s → IntermediateField.adjoin ℂ (Set.range x) :=
      fun a => ⟨x (i a), IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩⟩
    have h' : AlgebraicIndependent ℂ z :=
      AlgebraicIndependent.of_comp (IntermediateField.adjoin ℂ (Set.range x)).val ((eq _ i).mp hi)
    exact he.symm.le.trans h'.cardinalMk_le_trdeg
  · obtain ⟨s,i,hi,he⟩ := EAC21.Arc.basis_from_generators ℂ x
    let z : s → IntermediateField.adjoin (constants f) (Set.range (f ∘ x)) :=
      fun a => ⟨f (x (i a)), IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩⟩
    have h' : AlgebraicIndependent (constants f) z :=
      AlgebraicIndependent.of_comp
        (IntermediateField.adjoin (constants f) (Set.range (f ∘ x))).val ((eq _ i).mpr hi)
    exact he.symm.le.trans h'.cardinalMk_le_trdeg

end SEAC.Geo
