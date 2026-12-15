import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.AlgebraicIndependent.Defs

/-!
# Specializing independent parameters

Evaluation at a K-point can be performed both in K[t] and in F[t],
compatibly with passage from K to F. A prescribed denominator is kept
nonzero.
-/

noncomputable section
namespace SEAC.Geo
open MvPolynomial Set

variable {K F C E : Type} [Field K] [Field F] [Field C] [Field E]
  [Algebra K F] [Algebra K C] [Algebra K E] [Algebra C E] [Algebra F E]
  [IsScalarTower K C E] [IsScalarTower K F E]
  {ι : Type} {t : ι → C}

theorem parameter_map (t : ι → C) (p : MvPolynomial ι K) :
    aeval (algebraMap C E ∘ t) (map (algebraMap K F) p) =
      algebraMap C E (aeval t p) := by
  rw [map_aeval,aeval_eq_eval₂Hom,eval₂Hom_map_hom]
  apply eval₂Hom_congr _ rfl rfl
  rw [← IsScalarTower.algebraMap_eq, ← IsScalarTower.algebraMap_eq]

theorem parameter_eval (v : ι → K) (p : MvPolynomial ι K) :
    aeval (algebraMap K F ∘ v) (map (algebraMap K F) p) =
      algebraMap K F (eval v p) := by
  rw [aeval_eq_eval₂Hom,eval₂Hom_map_hom,eval₂_comp]
  rfl

theorem scalar_specialization [Infinite K] (ht : AlgebraicIndependent K t)
    (hw : AlgebraicIndependent F (algebraMap C E ∘ t)) :
    ∃ φ : Algebra.adjoin K (range t) →+* Algebra.adjoin F (range (algebraMap C E ∘ t)),
      (∀ a, (φ a : E) = algebraMap C E a) ∧
      ∀ d, d ≠ 0 → ∃ (f : Algebra.adjoin K (range t) →+* K)
        (g : Algebra.adjoin F (range (algebraMap C E ∘ t)) →ₐ[F] F),
          f d ≠ 0 ∧ ∀ a, g (φ a) = algebraMap K F (f a) := by
  let φ := hw.aevalEquiv.toAlgHom.toRingHom.comp
    ((map (algebraMap K F)).comp ht.repr.toRingHom)
  refine ⟨φ,?_,?_⟩
  · intro a
    change aeval _ (map (algebraMap K F) (ht.repr a)) = _
    rw [parameter_map,ht.aeval_repr]
  · intro d hd
    have hex : ∃ v, eval v (ht.repr d) ≠ 0 := by
      by_contra! h
      have h' : ht.repr d = 0 := MvPolynomial.funext fun v => by rw [h,map_zero]
      exact hd (Subtype.ext (by rw [← ht.aeval_repr d,h',map_zero]; rfl))
    obtain ⟨v,hv⟩ := hex
    refine ⟨(eval v).comp ht.repr.toRingHom,
      (aeval (algebraMap K F ∘ v)).comp hw.repr,hv,?_⟩
    intro a
    change aeval (algebraMap K F ∘ v)
      (hw.aevalEquiv.symm (hw.aevalEquiv (map (algebraMap K F) (ht.repr a)))) =
        algebraMap K F (eval v (ht.repr a))
    rw [AlgEquiv.symm_apply_apply,parameter_eval]

end SEAC.Geo
