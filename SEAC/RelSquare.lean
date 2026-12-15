import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Algebra.Algebra.Hom.Rat

/-!
# Derivations with arbitrarily assigned values on independent elements

A square-zero extension records the values and derivatives at once.
Over a field of characteristic zero formal smoothness supplies the
required lift from the polynomial subalgebra to the entire field.
-/

noncomputable section
namespace SEAC.Rel
open Set TrivSqZeroExt
open scoped Classical

variable {E : Type} [Field E] [CharZero E]

theorem smooth_field (k : Type) [Field k] [Algebra k E] :
    Algebra.FormallySmooth k E := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis k E
  have := hs.isAlgebraic_field
  exact Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hs.1

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem smooth_adjoin {ι : Type} (x : ι → E) :
    Algebra.FormallySmooth (Algebra.adjoin ℚ (range x)) E := by
  let B := Algebra.adjoin ℚ (range x)
  let L := IntermediateField.adjoin ℚ (range x)
  have : Algebra.FormallySmooth B L := .of_isLocalization (nonZeroDivisors B)
  have : Algebra.FormallySmooth L E := smooth_field L
  exact .comp B L E

theorem fst_nilpotent (E : Type) [Field E] [CharZero E] :
    IsNilpotent (RingHom.ker (fstHom ℚ E E).toRingHom) := by
  refine ⟨2, ?_⟩
  let I := RingHom.ker (fstHom ℚ E E).toRingHom
  change I ^ (2 : ℕ) = ⊥
  refine (_root_.pow_two I).trans ?_
  apply le_bot_iff.mp
  refine Ideal.mul_le.mpr (fun x hx y hy => Ideal.mem_bot.mpr ?_)
  change x.fst = 0 at hx
  change y.fst = 0 at hy
  apply TrivSqZeroExt.ext <;> simp [hx,hy]

theorem lift_square (B : Subalgebra ℚ E) [Algebra.FormallySmooth B E]
    (q : B →ₐ[ℚ] TrivSqZeroExt E E) (hq : ∀ a : B, (q a).fst = a.val) :
    ∃ f : E →+* TrivSqZeroExt E E, (∀ x, (f x).fst = x) ∧ ∀ a : B, f a.val = q a := by
  let : Algebra B (TrivSqZeroExt E E) := q.toAlgebra
  let p : TrivSqZeroExt E E →ₐ[B] E :=
    { (fstHom ℚ E E).toRingHom with commutes' := hq }
  have hp : Function.Surjective p := fst_surjective
  have hn : IsNilpotent (RingHom.ker p.toRingHom) := fst_nilpotent E
  let f := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id B E) p hp hn
  exact ⟨f.toRingHom,
    Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id B E) p hp hn,
    fun a => f.commutes a⟩

theorem derivation_of_square (f : E →+* TrivSqZeroExt E E) (hf : ∀ x, (f x).fst = x) :
    ∃ D : Derivation ℚ E E, ∀ x, D x = (f x).snd := by
  let d : E →ₗ[ℚ] E := ((sndHom E E).restrictScalars ℚ).comp f.toRatAlgHom.toLinearMap
  have hd (x y : E) : d (x*y) = x • d y + y • d x := by
    change (f (x*y)).snd = x • (f y).snd + y • (f x).snd
    rw [map_mul, snd_mul, hf x, hf y]
    simp [mul_comm]
  exact ⟨Derivation.mk' d hd, fun _ => rfl⟩

end SEAC.Rel
