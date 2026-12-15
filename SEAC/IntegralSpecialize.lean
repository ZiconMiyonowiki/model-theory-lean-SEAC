import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-!
# Extending a specialization to integral coefficients

A prime above the kernel supplies a domain in which integral coefficients
specialize. Over algebraically closed constants their specialized values
are again scalars.
-/

noncomputable section
namespace SEAC.Geo

theorem integral_scalar {K L : Type} [Field K] [CommRing L] [IsDomain L]
    [Algebra K L] [IsAlgClosed K] {x : L} (h : IsIntegral K x) :
    ∃ y : K, algebraMap K L y = x := by
  obtain ⟨y,hy⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral
    (k := K) (K := integralClosure K L)).surjective (⟨x,h⟩ : integralClosure K L)
  exact ⟨y,congrArg Subtype.val hy⟩

theorem specialize_over {F B S : Type} [Field F] [CommRing B] [CommRing S] [IsDomain S]
    [Algebra F B] [Algebra F S] [Algebra B S] [IsScalarTower F B S]
    [Algebra.IsIntegral B S] (hi : Function.Injective (algebraMap B S))
    (g : B →ₐ[F] F) :
    ∃ (L : Type) (_ : CommRing L) (_ : IsDomain L) (_ : Algebra F L)
      (h : S →ₐ[F] L), ∀ b, h (algebraMap B S b) = algebraMap F L (g b) := by
  let p := RingHom.ker g
  have : p.IsPrime := RingHom.ker_isPrime g
  have hker : RingHom.ker (algebraMap B S) ≤ p :=
    fun b hb => (show b = 0 from hi ((RingHom.mem_ker.mp hb).trans (map_zero _).symm)).symm ▸
      p.zero_mem
  obtain ⟨J,hJ,he⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain p hker
  let L := S ⧸ J
  let h := Ideal.Quotient.mkₐ F J
  refine ⟨L,inferInstance,inferInstance,inferInstance,h,?_⟩
  intro b
  rw [← h.commutes,← sub_eq_zero,← map_sub,IsScalarTower.algebraMap_apply F B S,← map_sub]
  change Ideal.Quotient.mk J _ = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  change b - algebraMap F B (g b) ∈ J.under B
  rw [he]
  change g (b - algebraMap F B (g b)) = 0
  rw [map_sub,g.commutes]
  exact sub_self _

theorem map_closures {A B C E : Type} [CommRing A] [CommRing B] [Field C] [Field E]
    [Algebra A C] [Algebra B E] (φ : A →+* B) (e : C →+* E)
    (he : ∀ a, algebraMap B E (φ a) = e (algebraMap A C a)) :
    ∃ ψ : integralClosure A C →+* integralClosure B E,
      (∀ u, (ψ u : E) = e u) ∧ ∀ a, ψ (algebraMap A _ a) = algebraMap B _ (φ a) := by
  have h (u : integralClosure A C) : e u ∈ integralClosure B E :=
    IsIntegral.map_of_comp_eq φ e (RingHom.ext he) u.property
  let ψ : integralClosure A C →+* integralClosure B E :=
    { toFun := fun u => ⟨_,h u⟩
      map_one' := Subtype.ext (map_one e)
      map_mul' := fun u v => Subtype.ext (map_mul e u.val v.val)
      map_zero' := Subtype.ext (map_zero e)
      map_add' := fun u v => Subtype.ext (map_add e u.val v.val) }
  exact ⟨ψ,fun _ => rfl,fun a => Subtype.ext (he a).symm⟩

theorem specialize_constants {A I K F L : Type}
    [CommRing A] [CommRing I] [Field K] [Field F] [CommRing L] [IsDomain L]
    [Algebra A I] [Algebra.IsIntegral A I] [Algebra K F] [Algebra F L] [IsAlgClosed K]
    (f : A →+* K) (r : I →+* L)
    (hr : ∀ a, r (algebraMap A I a) = algebraMap F L (algebraMap K F (f a))) (v : I) :
    ∃ k : K, algebraMap F L (algebraMap K F k) = r v := by
  let a := (algebraMap F L).comp (algebraMap K F)
  let : Algebra K L := a.toAlgebra
  have he : (algebraMap K L).comp f = r.comp (algebraMap A I) :=
    RingHom.ext fun d => (hr d).symm
  exact integral_scalar (IsIntegral.map_of_comp_eq f r he (Algebra.IsIntegral.isIntegral v))

end SEAC.Geo
