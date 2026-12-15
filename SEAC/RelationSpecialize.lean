import SEAC.IntegralSpecialize
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Descent of linear relations under specialization
-/

noncomputable section
namespace SEAC.Geo
open scoped Classical

variable {K F C E : Type} [Field K] [Field F] [Field C] [Field E]
  [Algebra K F] [Algebra F E] [Algebra C E] {β : Type} [Fintype β]

theorem zero_of_specialization {A I S : Type} [CommRing A] [CommRing I] [CommRing S]
    [Algebra A I] [Algebra.IsIntegral A I] [Algebra F S] [IsAlgClosed K]
    {L : Type} [CommRing L] [IsDomain L] [Algebra F L] (f : A →+* K)
    (ψ : I →+* S) (h : S →ₐ[F] L)
    (he : ∀ a, h (ψ (algebraMap A I a)) = algebraMap F L (algebraMap K F (f a)))
    (u : β → I) (y : β → F) (hi : LinearIndependent K y)
    (hr : ∑ i, ψ (u i) * algebraMap F S (y i) = 0)
    {j : β} {d : A} (hj : u j = algebraMap A I d) : f d = 0 := by
  choose k hk using fun i => specialize_constants f (h.toRingHom.comp ψ) he (u i)
  have hk' (i : β) : algebraMap F L (algebraMap K F (k i)) = h (ψ (u i)) := hk i
  have hs : ∑ i, (k i) • y i = 0 := by
    apply (algebraMap F L).injective
    rw [map_zero,← map_zero h,← hr,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Algebra.smul_def,map_mul,hk',map_mul,h.commutes]
  have ht := hk' j
  rw [hj,he,Fintype.linearIndependent_iff.mp hi k hs j] at ht
  exact (algebraMap K F).injective ((algebraMap F L).injective ht.symm)

theorem no_relation_specialization [Algebra K C] [IsAlgClosed K] (A : Subalgebra K C) (B : Subalgebra F E)
    (φ : A →+* B) (hφ : ∀ a, (φ a : E) = algebraMap C E a)
    (f : A →+* K) (g : B →ₐ[F] F) (he : ∀ a, g (φ a) = algebraMap K F (f a))
    (u : β → integralClosure A C) (y : β → F) (hi : LinearIndependent K y)
    (hr : ∑ i, algebraMap C E (u i) * algebraMap F E (y i) = 0)
    {j : β} {d : A} (hj : u j = algebraMap A _ d) : f d = 0 := by
  let S := integralClosure B E
  obtain ⟨ψ,hψ,hψ'⟩ := map_closures φ (algebraMap C E) hφ
  have hinj : Function.Injective (algebraMap B S) := by
    intro a b hab
    exact Subtype.ext (congrArg (fun s : S => s.val) hab)
  obtain ⟨L,_,_,_,h,hh⟩ := specialize_over hinj g
  refine zero_of_specialization f ψ h ?_ u y hi ?_ hj
  · intro a
    rw [hψ',hh,he]
  · apply (show Function.Injective S.val from Subtype.val_injective)
    rw [map_sum,map_zero]
    simp only [map_mul,Subalgebra.val_apply,hψ]
    exact hr

end SEAC.Geo
