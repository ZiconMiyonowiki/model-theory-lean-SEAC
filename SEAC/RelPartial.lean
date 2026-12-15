import SEAC.RelAdapted
import SEAC.RelDerivation

/-!
# Algebraic logarithms as part of a differential coordinate system

Partial derivatives are available on any common field containing the
specified independent family, with no prescribed values on its complement.
-/

noncomputable section
namespace SEAC.Rel
open Set Module Cardinal
open scoped Classical

variable {A : Submodule ℚ ℂ} {T U : Set ℂ}

theorem Adapted.derivation (h : Adapted A T U) (sc : SC)
    (L : IntermediateField ℚ ℂ) (hL : T ⊆ L) (d : T → L) :
    ∃ D : Derivation ℚ L L, ∀ i : T, D ⟨i.val,hL i.property⟩ = d i := by
  let z : T → L := fun i => ⟨i.val,hL i.property⟩
  have hz : AlgebraicIndependent ℚ z :=
    (AlgHom.algebraicIndependent_iff (x := z) L.val L.val.injective).mp (h.independent sc)
  exact independent_derivation hz d

theorem Adapted.partial_derivative (h : Adapted A T U) (sc : SC)
    (L : IntermediateField ℚ ℂ) (hL : T ⊆ L) (j : T) :
    ∃ D : Derivation ℚ L L, D ⟨j.val,hL j.property⟩ = 1 ∧
      ∀ i : T, i ≠ j → D ⟨i.val,hL i.property⟩ = 0 := by
  obtain ⟨D,hD⟩ := h.derivation sc L hL (fun i => if i = j then 1 else 0)
  exact ⟨D, by simp [hD], fun i hi => by simp [hD,hi]⟩

theorem Adapted.finite_partials [FiniteDimensional ℚ A]
    (h : Adapted A T U) (sc : SC) {S : Set ℂ} (hS : S.Finite) :
    ∃ L : IntermediateField ℚ ℂ, L.FG ∧ S ⊆ L ∧ (A : Set ℂ) ⊆ L ∧
      ∃ hL : T ⊆ L, ∀ j : T, ∃ D : Derivation ℚ L L, D ⟨j.val,hL j.property⟩ = 1 ∧
        ∀ i : T, i ≠ j → D ⟨i.val,hL i.property⟩ = 0 := by
  let L := IntermediateField.adjoin ℚ (S ∪ U)
  have hU : U ⊆ L := fun _ hx => IntermediateField.subset_adjoin _ _ (Or.inr hx)
  have hA : A ≤ L.toSubmodule := by
    rw [← h.span]
    exact Submodule.span_le.mpr hU
  have hL : T ⊆ L := h.subset.trans hU
  exact ⟨L, IntermediateField.fg_adjoin_of_finite (hS.union h.finite.2),
    fun _ hx => IntermediateField.subset_adjoin _ _ (Or.inl hx),
    fun _ hx => hA hx, hL, h.partial_derivative sc L hL⟩

theorem Adapted.complex_derivation (h : Adapted A T U) (sc : SC) (d : T → ℂ) :
    ∃ D : Derivation ℚ ℂ ℂ, ∀ i : T, D i.val = d i :=
  independent_derivation (h.independent sc) d

/-- The derivative of every algebraic number vanishes, with no condition
on the transcendence basis outside the prescribed logarithms. -/
theorem derivative_algebraic {E : Type} [Field E] [CharZero E]
    (D : Derivation ℚ E E) {x : E} (hx : IsAlgebraic ℚ x) : D x = 0 := by
  have h := D.map_aeval (minpoly ℚ x) x
  rw [minpoly.aeval, map_zero, smul_eq_mul] at h
  exact (mul_eq_zero.mp h.symm).resolve_left
    ((minpoly.irreducible hx.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval ℚ x))

theorem Adapted.derivative_exp (h : Adapted A T U) (D : Derivation ℚ ℂ ℂ)
    {x : ℂ} (hx : x ∈ T) : D (Complex.exp x) = 0 :=
  derivative_algebraic D ((mem_Aalg _ _).mp (h.alg_subset hx)).2

end SEAC.Rel
