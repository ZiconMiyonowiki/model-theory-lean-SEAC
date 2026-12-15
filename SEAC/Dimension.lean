import EAC21.Dimension
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Ideal.HasGoingUp
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.FieldTheory.FinTrdeg
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-!
# Dimensions of affine coordinate domains

We use Krull dimension in the geometric statements and transcendence degree
in the arithmetic and projection arguments. This file compares them.
-/

noncomputable section
namespace SEAC
open Cardinal Algebra

/-- Integral inclusions preserve finite chains of prime ideals in both directions. -/
theorem integral_dim (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
    [FaithfulSMul R S] [Algebra.IsIntegral R S] : ringKrullDim R = ringKrullDim S := by
  apply le_antisymm
  · refine iSup_le fun l : LTSeries (PrimeSpectrum R) => ?_
    obtain ⟨P, hp, hl⟩ := (inferInstance : Nonempty (l.head.asIdeal.primesOver S))
    let : P.IsPrime := hp
    let : P.LiesOver l.head.asIdeal := hl
    obtain ⟨L, he, _⟩ := Ideal.exists_ltSeries_of_hasGoingUp l P
    exact he ▸ Order.LTSeries.length_le_krullDim L
  · refine Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R S)) ?_
    intro P Q h
    exact Ideal.IsIntegral.under_lt_under (R := R) (show P.asIdeal < Q.asIdeal from h)

/-- The natural number measuring the transcendence degree of a finite type
domain also measures its Krull dimension. -/
theorem dimension_pair (k R : Type) [Field k] [CommRing R] [IsDomain R]
    [Algebra k R] [Algebra.FiniteType k R] :
    ∃ d : ℕ, ringKrullDim R = d ∧ Algebra.trdeg k R = (d : Cardinal) := by
  obtain ⟨d, f, hf, hint⟩ := exists_integral_inj_algHom_of_fg k R
  let B := MvPolynomial (Fin d) k
  let : Algebra B R := f.toAlgebra
  have : FaithfulSMul B R := (faithfulSMul_iff_algebraMap_injective B R).mpr hf
  have : Algebra.IsIntegral B R := ⟨hint⟩
  have : IsScalarTower k B R := IsScalarTower.of_algebraMap_eq fun x => (f.commutes x).symm
  refine ⟨d, ?_, ?_⟩
  · rw [← integral_dim B R]
    simp [B, MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite]
  · rw [← trdeg_add_eq k B (A := R), trdeg_eq_zero (R := B) (A := R), add_zero]
    simp [B, MvPolynomial.trdeg_of_isDomain]

open scoped IntermediateField.algebraAdjoinAdjoin
open MvPolynomial

/-- The trdeg of a tuple can be computed on its polynomial algebra. -/
theorem trdeg_generated (k : Type) [Field k] {L : Type} [Field L] [Algebra k L] (S : Set L) :
    Algebra.trdeg k (IntermediateField.adjoin k S) = Algebra.trdeg k (Algebra.adjoin k S) := by
  rw [← trdeg_add_eq k (Algebra.adjoin k S) (A := IntermediateField.adjoin k S),
    trdeg_eq_zero (R := Algebra.adjoin k S) (A := IntermediateField.adjoin k S), add_zero]

/-- A tuple with a given polynomial kernel has dimension equal to the
transcendence degree of the field it generates. -/
theorem tuple_dimension (k : Type) [Field k] {L : Type} [Field L] [Algebra k L]
    {ι : Type} [Fintype ι] (x : ι → L) :
    ∃ d : ℕ, ringKrullDim (MvPolynomial ι k ⧸ RingHom.ker (aeval (R := k) x)) = d ∧
      Algebra.trdeg k (IntermediateField.adjoin k (Set.range x)) = (d : Cardinal) := by
  let f := aeval (R := k) x
  have hk : RingHom.ker f.rangeRestrict = RingHom.ker f := by
    ext g
    rw [RingHom.mem_ker, RingHom.mem_ker, ← Subtype.val_inj]
    rfl
  let e := Ideal.quotientKerAlgEquivOfSurjective f.rangeRestrict_surjective
  have : Algebra.FiniteType k f.range := Algebra.FiniteType.of_surjective _ f.rangeRestrict_surjective
  rw [trdeg_generated, Algebra.adjoin_range_eq_range_aeval]
  change ∃ d : ℕ, ringKrullDim (MvPolynomial ι k ⧸ RingHom.ker f) = d ∧
    Algebra.trdeg k f.range = (d : Cardinal)
  rw [← hk, ringKrullDim_eq_of_ringEquiv e.toRingEquiv]
  exact dimension_pair k f.range

end SEAC
