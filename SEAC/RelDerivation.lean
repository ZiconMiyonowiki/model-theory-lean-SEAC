import SEAC.RelSquare

/-!
# Arbitrary prescribed first derivatives on an independent family
-/

noncomputable section
namespace SEAC.Rel
open Set TrivSqZeroExt
open scoped Classical

variable {E : Type} [Field E] [CharZero E] {ι : Type} {x : ι → E}

theorem independent_derivation (h : AlgebraicIndependent ℚ x) (d : ι → E) :
    ∃ D : Derivation ℚ E E, ∀ i, D (x i) = d i := by
  let B := Algebra.adjoin ℚ (range x)
  let w : ι → TrivSqZeroExt E E := fun i => ⟨x i, d i⟩
  let e : MvPolynomial ι ℚ →ₐ[ℚ] TrivSqZeroExt E E := MvPolynomial.aeval w
  let q : B →ₐ[ℚ] TrivSqZeroExt E E := e.comp h.repr
  have h₀ : (fstHom ℚ E E).comp e = MvPolynomial.aeval x := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, show e = MvPolynomial.aeval w from rfl,
        MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    rfl
  have hq (a : B) : (q a).fst = a.val := by
    change ((fstHom ℚ E E).comp e) (h.repr a) = _
    rw [h₀, h.aeval_repr]
  have : Algebra.FormallySmooth B E := smooth_adjoin x
  obtain ⟨f,hf,hf'⟩ := lift_square B q hq
  obtain ⟨D,hD⟩ := derivation_of_square f hf
  refine ⟨D, fun i => ?_⟩
  let a := h.aevalEquiv (MvPolynomial.X i)
  have ha : a.val = x i := MvPolynomial.aeval_X x i
  rw [hD, ← ha, hf' a]
  change (e (h.aevalEquiv.symm (h.aevalEquiv (MvPolynomial.X i)))).snd = _
  rw [AlgEquiv.symm_apply_apply, show e = MvPolynomial.aeval w from rfl, MvPolynomial.aeval_X]
  rfl

theorem independent_partial (h : AlgebraicIndependent ℚ x) (j : ι) :
    ∃ D : Derivation ℚ E E, D (x j) = 1 ∧ ∀ i, i ≠ j → D (x i) = 0 := by
  obtain ⟨D,hD⟩ := independent_derivation h (fun i => if i = j then 1 else 0)
  exact ⟨D, by simp [hD], fun i hi => by simp [hD,hi]⟩

end SEAC.Rel
