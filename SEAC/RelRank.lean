import SEAC.RelSpan

/-!
# Absolute Schanuel bounds for finite subspaces and tuples
-/

noncomputable section
namespace SEAC.Rel
open Set Module Cardinal
open scoped Classical

variable {A : Submodule ℚ ℂ}

theorem basis_span {ι : Type} (b : Basis ι ℚ A) :
    Submodule.span ℚ (range (A.subtype ∘ b)) = A := by
  rw [range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]

theorem trdeg_basis {ι : Type} (b : Basis ι ℚ A) :
    Algebra.trdeg ℚ (field A) = Algebra.trdeg ℚ (generated (range (A.subtype ∘ b))) := by
  rw [← trdeg_span, basis_span]

theorem field_finite (A : Submodule ℚ ℂ) [FiniteDimensional ℚ A] :
    FinTrdeg ℚ (field A) := by
  rw [finTrdeg_iff_trdeg, trdeg_basis (finBasis ℚ A)]
  exact finTrdeg_iff_trdeg.mp (finite_generated (finite_range _))

theorem K_finite (A : Submodule ℚ ℂ) [FiniteDimensional ℚ A] : FinTrdeg ℚ (K A) := by
  rw [finTrdeg_iff_trdeg, K, trdeg_closed]
  exact finTrdeg_iff_trdeg.mp (field_finite A)

theorem SC.space (sc : SC) (A : Submodule ℚ ℂ) [FiniteDimensional ℚ A] :
    (finrank ℚ A : Cardinal) ≤ Algebra.trdeg ℚ (field A) := by
  let b := finBasis ℚ A
  have hb := b.linearIndependent.map' A.subtype
    (LinearMap.ker_eq_bot.mpr A.injective_subtype)
  rw [trdeg_basis b, generated, ← range_comp]
  exact sc _ _ hb

theorem SC.tuple (sc : SC) {ι : Type} [Finite ι] (z : ι → ℂ) :
    (finrank ℚ (Submodule.span ℚ (range z)) : Cardinal) ≤ Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ (range z ∪ range (Complex.exp ∘ z))) := by
  have h : FiniteDimensional ℚ (Submodule.span ℚ (range z)) :=
    FiniteDimensional.span_of_finite ℚ (finite_range z)
  have H := sc.space (Submodule.span ℚ (range z))
  rw [trdeg_span, generated, ← range_comp] at H
  exact H

/-- The rank increment is the rank of the images modulo A, even for repeated values. -/
theorem rank_incr (A : Submodule ℚ ℂ) [FiniteDimensional ℚ A] {S : Set ℂ}
    (hS : S.Finite) :
    finrank ℚ (A ⊔ Submodule.span ℚ S : Submodule ℚ ℂ) =
      finrank ℚ A + finrank ℚ (Submodule.span ℚ (A.mkQ '' S)) := by
  have h : FiniteDimensional ℚ (Submodule.span ℚ S) :=
    FiniteDimensional.span_of_finite ℚ hS
  let P := A ⊔ Submodule.span ℚ S
  have hAP : A ≤ P := le_sup_left
  have hsum := (A.mkQ.domRestrict P).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, Submodule.ker_mkQ] at hsum
  have hk : finrank ℚ (A.comap P.subtype) = finrank ℚ A :=
    (Submodule.submoduleOfEquivOfLe hAP).finrank_eq
  rw [hk, add_comm] at hsum
  dsimp only [P] at hsum
  rw [Submodule.map_sup, Submodule.mkQ_map_self, bot_sup_eq, Submodule.map_span] at hsum
  exact hsum.symm

end SEAC.Rel
