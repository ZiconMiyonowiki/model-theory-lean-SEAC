import SEAC.Dimension
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.Algebra.MvPolynomial.Cardinal

/-!
# Changing the field of constants inside the complex numbers

The field maps below need not preserve the exponential. We first act on an
algebraic tuple and only impose exponential equations on its image.
-/

noncomputable section
namespace SEAC.Geo
open Cardinal

theorem countable_base (K : Type) [Field K] [CharZero K]
    (h : Algebra.trdeg ℚ K < ℵ₀) : #K ≤ ℵ₀ := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ K
  have := hs.isAlgebraic
  refine (Algebra.IsAlgebraic.cardinalMk_le_max (Algebra.adjoin ℚ (Set.range
    (Subtype.val : s → K))) K).trans (max_le ?_ le_rfl)
  rw [← Cardinal.mk_congr hs.1.aevalEquiv.toEquiv]
  refine MvPolynomial.cardinalMk_le_max.trans (sup_le (sup_le mk_le_aleph0 ?_) le_rfl)
  exact (hs.cardinalMk_eq_trdeg.trans_lt h).le

theorem big_complex : ℵ₀ < #ℂ := by
  rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum

/-- Extend an isomorphism of small subfields to an automorphism of ℂ. -/
theorem extend_equiv {K L E : Type} [Field K] [Field L] [Field E] [IsAlgClosed E]
    [Algebra K E] [Algebra L ℂ] (hcard : #E = #ℂ)
    (e : K ≃+* L) (hk : #K ≤ ℵ₀) :
    ∃ σ : E ≃+* ℂ, ∀ x : K, σ (algebraMap K E x) = algebraMap L ℂ (e x) := by
  have hl : #L ≤ ℵ₀ := (mk_congr e.toEquiv).symm.le.trans hk
  obtain ⟨u, hu⟩ := exists_isTranscendenceBasis K E
  obtain ⟨v, hv⟩ := exists_isTranscendenceBasis L ℂ
  have hu' := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
    _ hu hk (hcard.symm ▸ big_complex)
  have hv' := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
    _ hv hl big_complex
  obtain ⟨a⟩ := Cardinal.eq.mp (hu'.symm.trans (hcard.trans hv'))
  let U := Algebra.adjoin K (Set.range (Subtype.val : u → E))
  let V := Algebra.adjoin L (Set.range (Subtype.val : v → ℂ))
  let phi : U ≃+* V := hu.1.aevalEquiv.symm.toRingEquiv.trans
    ((MvPolynomial.mapEquiv u e).trans
      ((MvPolynomial.renameEquiv L a).toRingEquiv.trans hv.1.aevalEquiv.toRingEquiv))
  have hE (x : K) : phi (algebraMap K U x) = algebraMap L V (e x) := by
    change hv.1.aevalEquiv (MvPolynomial.renameEquiv L a
      (MvPolynomial.mapEquiv u e (hu.1.aevalEquiv.symm (algebraMap K U x)))) = _
    rw [AlgEquiv.commutes]
    change hv.1.aevalEquiv (MvPolynomial.renameEquiv L a
      (MvPolynomial.map e.toRingHom (MvPolynomial.C x))) = _
    rw [MvPolynomial.map_C]
    change hv.1.aevalEquiv (MvPolynomial.renameEquiv L a
      (algebraMap L (MvPolynomial u L) (e x))) = _
    rw [AlgEquiv.commutes, AlgEquiv.commutes]
  have : IsAlgClosure U E := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hu
  have : IsAlgClosure V ℂ := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hv
  refine ⟨IsAlgClosure.equivOfEquiv E ℂ phi, fun x => ?_⟩
  exact (IsAlgClosure.equivOfEquiv_algebraMap E ℂ phi
    (algebraMap K U x)).trans (congrArg (algebraMap V ℂ) (hE x))

theorem extend_small {K L : IntermediateField ℚ ℂ} (e : K ≃+* L)
    (hk : Algebra.trdeg ℚ K < ℵ₀) :
    ∃ σ : ℂ ≃+* ℂ, ∀ x : K, σ x = (e x : ℂ) :=
  extend_equiv (E := ℂ) rfl e (countable_base _ hk)

/-- If a function field has finite transcendence degree over ℂ, its generic
point can be viewed in ℂ, fixing any prescribed small field of constants. -/
theorem embed_complex (F : Type) [Field F] [Algebra ℂ F] (hF : Algebra.trdeg ℂ F < ℵ₀)
    (K : IntermediateField ℚ ℂ) (hK : Algebra.trdeg ℚ K < ℵ₀) :
    ∃ f : F →+* ℂ, ∀ c ∈ K, f (algebraMap ℂ F c) = c := by
  let E := AlgebraicClosure F
  let ι := (algebraMap F E).comp (algebraMap ℂ F)
  have he : Algebra.trdeg ℂ E < ℵ₀ := by
    rw [← trdeg_add_eq ℂ F (A := E), trdeg_eq_zero (R := F) (A := E), add_zero]
    exact hF
  have hc : #E = #ℂ := by
    obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℂ E
    refine le_antisymm ?_ (mk_le_of_injective ι.injective)
    apply (IsAlgClosed.cardinal_le_max_transcendence_basis' _ hs).trans
    exact max_le (max_le le_rfl ((hs.cardinalMk_eq_trdeg.trans_lt he).le.trans
      big_complex.le)) big_complex.le
  let : Algebra K E := (ι.comp (algebraMap K ℂ)).toAlgebra
  obtain ⟨σ,hσ⟩ := extend_equiv hc (RingEquiv.refl K) (countable_base _ hK)
  exact ⟨σ.toRingHom.comp (algebraMap F E), fun c h => hσ ⟨c,h⟩⟩

end SEAC.Geo
