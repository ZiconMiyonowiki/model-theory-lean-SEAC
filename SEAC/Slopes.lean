import SEAC.Rank
import SEAC.ComplexField
import Mathlib.FieldTheory.AlgebraicClosure

/-!
# Independent coefficients for a generic hyperplane

One extra coefficient, absent from the equation, is useful. Swapping it
with any actual coefficient is a field automorphism fixing the original
tuple. This replaces an argument with differentials at a smooth point.
-/

noncomputable section
namespace SEAC.Geo
open Cardinal MvPolynomial

variable {ι : Type} {K : Base ℂ}

set_option maxHeartbeats 450000 in
theorem basis_permutation {I : Type} {x : I → ℂ} (hx : IsTranscendenceBasis K x)
    (π : Equiv.Perm I) :
    ∃ σ : ℂ ≃+* ℂ, (∀ c ∈ K, σ c = c) ∧ ∀ i, σ (x i) = x (π i) := by
  let S := Algebra.adjoin K (Set.range x)
  let e : S ≃ₐ[K] S := (hx.1.aevalEquiv.symm.trans
    (renameEquiv K π)).trans hx.1.aevalEquiv
  have : IsAlgClosure S ℂ := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hx
  let σ := IsAlgClosure.equivOfEquiv ℂ ℂ e.toRingEquiv
  have hσ (s : S) : σ (algebraMap S ℂ s) = algebraMap S ℂ (e s) :=
    IsAlgClosure.equivOfEquiv_algebraMap _ _ _ s
  refine ⟨σ, ?_, ?_⟩
  · intro c hc
    have H := hσ (algebraMap K S ⟨c,hc⟩)
    rw [AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply] at H
    exact H
  · intro i
    have he : e (hx.1.aevalEquiv (X i)) = hx.1.aevalEquiv (X (π i)) := by
      change hx.1.aevalEquiv ((renameEquiv K π)
        (hx.1.aevalEquiv.symm (hx.1.aevalEquiv (X i)))) = _
      rw [AlgEquiv.symm_apply_apply]
      change hx.1.aevalEquiv (rename π (X i)) = _
      rw [rename_X]
    have H := hσ (hx.1.aevalEquiv (X i))
    rw [he] at H
    simpa only [S, hx.1.algebraMap_aevalEquiv, aeval_X] using H

/-- All swaps are available simultaneously over the chosen small field. -/
theorem slopes (ι : Type) [Fintype ι] (hK : Algebra.trdeg ℚ K < ℵ₀) :
    ∃ l : Option ι → ℂ, AlgebraicIndependent K l ∧ ∀ i : ι,
      ∃ σ : ℂ ≃+* ℂ, (∀ c ∈ K, σ c = c) ∧ σ (l none) = l (some i) ∧
        σ (l (some i)) = l none ∧ ∀ j, j ≠ i → σ (l (some j)) = l (some j) := by
  classical
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis K ℂ
  have he := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _
    hs (countable_base _ hK) big_complex
  obtain ⟨g⟩ := (Cardinal.le_def (Option ι) s).mp
    (by
      rw [← he]
      exact (Cardinal.lt_aleph0_iff_finite.mpr (inferInstance : Finite (Option ι))).le.trans big_complex.le)
  refine ⟨Subtype.val ∘ g,hs.1.comp _ g.injective,fun i => ?_⟩
  obtain ⟨σ,hσ,hx⟩ := basis_permutation hs (Equiv.swap (g none) (g (some i)))
  refine ⟨σ,hσ,?_,?_,?_⟩
  · simpa only [Function.comp_apply, Equiv.swap_apply_left] using hx (g none)
  · simpa only [Function.comp_apply, Equiv.swap_apply_right] using hx (g (some i))
  · intro j hj
    have h₁ : g (some j) ≠ g none := fun h => by cases g.injective h
    have h₂ : g (some j) ≠ g (some i) := fun h => hj (Option.some.inj (g.injective h))
    simpa only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h₁ h₂] using hx (g (some j))

end SEAC.Geo
