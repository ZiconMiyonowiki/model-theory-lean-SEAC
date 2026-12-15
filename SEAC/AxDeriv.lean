import EAC21.ArcCharacter
import Mathlib.FieldTheory.AlgebraicClosure

/-!
# Arbitrary first derivatives on a relatively independent family

Construct a derivation on a polynomial subalgebra by evaluating in the
dual numbers. Extend it through the formally smooth field extension.
-/

noncomputable section
namespace SEAC.Ax
open Set Cardinal Module Submodule
open EAC21.Arc
open scoped Classical
open TrivSqZeroExt
open scoped IntermediateField.algebraAdjoinAdjoin

variable {K E ι : Type} [Field K] [Field E] [Algebra K E] [CharZero K]

theorem prescribed_derivation {x : ι → E} (h : AlgebraicIndependent K x) (d : ι → E) :
    ∃ D : Derivation K E E, ∀ i, D (x i) = d i := by
  let B := Algebra.adjoin K (range x)
  let L := IntermediateField.adjoin K (range x)
  let w : ι → TrivSqZeroExt E E := fun i => ⟨x i, d i⟩
  let e : MvPolynomial ι K →ₐ[K] TrivSqZeroExt E E := MvPolynomial.aeval w
  let q : B →ₐ[K] TrivSqZeroExt E E := e.comp h.repr
  have h₀ : (fstHom K E E).comp e = MvPolynomial.aeval x := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, show e = MvPolynomial.aeval w from rfl,
      MvPolynomial.aeval_X,MvPolynomial.aeval_X]
    rfl
  have hq (a : B) : (q a).fst = a.val := by
    change ((fstHom K E E).comp e) (h.repr a) = _
    rw [h₀,h.aeval_repr]
  let g : B →ₗ[K] E := ((sndHom E E).restrictScalars K).comp q.toLinearMap
  have hg (a b : B) : g (a*b) = a • g b + b • g a := by
    change (q (a*b)).snd = a.val * (q b).snd + b.val * (q a).snd
    rw [map_mul,snd_mul,hq,hq]
    simp [mul_comm]
  let δ := Derivation.mk' g hg
  have : Algebra.FormallySmooth B L := .of_isLocalization (nonZeroDivisors B)
  have : Algebra.FormallySmooth L E := smoothField L E
  have : Algebra.FormallySmooth B E := .comp B L E
  obtain ⟨D,hD⟩ := extendRelative δ
  refine ⟨D,fun i => ?_⟩
  let a := h.aevalEquiv (MvPolynomial.X i)
  have ha : algebraMap B E a = x i := MvPolynomial.aeval_X x i
  rw [← ha,hD]
  change (e (h.aevalEquiv.symm (h.aevalEquiv (MvPolynomial.X i)))).snd = _
  rw [AlgEquiv.symm_apply_apply,show e = MvPolynomial.aeval w from rfl,MvPolynomial.aeval_X]
  rfl

theorem derivations_separate {x : E} (hx : Transcendental K x) :
    ∃ D : Derivation K E E, D x = 1 := by
  have hi : AlgebraicIndependent K (fun _ : Unit => x) :=
    algebraicIndependent_unique_type_iff.mpr hx
  obtain ⟨D,hD⟩ := prescribed_derivation hi (fun _ => 1)
  exact ⟨D,hD ()⟩

theorem all_constants [IsAlgClosed K] (x : E) (h : ∀ D : Derivation K E E, D x = 0) :
    ∃ c : K, algebraMap K E c = x := by
  have ha : IsAlgebraic K x := by
    by_contra hn
    obtain ⟨D,hD⟩ := derivations_separate hn
    exact zero_ne_one ((h D).symm.trans hD)
  apply IntermediateField.mem_bot.mp
  rw [← IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure K E)]
  exact mem_algebraicClosure_iff.mpr ha

end SEAC.Ax
