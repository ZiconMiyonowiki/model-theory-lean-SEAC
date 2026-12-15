import SEAC.FlagOrbit
import SEAC.ComplexField

/-!
# Polynomial relations and field-automorphism orbits
-/

noncomputable section
namespace SEAC.Flag
open Set Cardinal IntermediateField
open scoped Classical IntermediateField.algebraAdjoinAdjoin

variable {ι : Type} {K : Base} {x y : ι → ℂ}

theorem ker_equiv {R A B C : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
    [Algebra R A] [Algebra R B] [Algebra R C] (f : A →ₐ[R] B) (g : A →ₐ[R] C)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (he : RingHom.ker f = RingHom.ker g) :
    ∃ e : B ≃ₐ[R] C, ∀ a, e (f a) = g a := by
  let ef := Ideal.quotientKerAlgEquivOfSurjective hf
  let eg := Ideal.quotientKerAlgEquivOfSurjective hg
  refine ⟨ef.symm.trans ((Ideal.quotientEquivAlgOfEq R he).trans eg),fun a => ?_⟩
  have h : ef.symm (f a) = Ideal.Quotient.mk _ a :=
    ef.symm_apply_eq.mpr (Ideal.quotientKerAlgEquivOfSurjective_mk hf a).symm
  rw [AlgEquiv.trans_apply,h,AlgEquiv.trans_apply,Ideal.quotientEquivAlgOfEq_mk]
  exact Ideal.quotientKerAlgEquivOfSurjective_mk hg a

def polynomialMap (K : Base) (x : ι → ℂ) :
    MvPolynomial ι K →ₐ[K] Algebra.adjoin K (range x) :=
  (MvPolynomial.aeval (R := K) x).codRestrict (Algebra.adjoin K (range x))
    (fun p => by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨_,rfl⟩)

theorem polynomialMap_surjective (K : Base) (x : ι → ℂ) :
    Function.Surjective (polynomialMap K x) := by
  rintro ⟨b,hb⟩
  rw [Algebra.adjoin_range_eq_range_aeval] at hb
  obtain ⟨p,rfl⟩ := hb
  exact ⟨p,rfl⟩

theorem polynomialMap_ker (K : Base) (x : ι → ℂ) :
    RingHom.ker (polynomialMap K x) = RingHom.ker (MvPolynomial.aeval (R := K) x) := by
  ext p
  rw [RingHom.mem_ker,RingHom.mem_ker,← Subtype.val_inj]
  rfl

theorem sameKernel_orbit_of_finite (hK : FiniteBase K) (hx : td K (range x) < ℵ₀)
    (h : RingHom.ker (MvPolynomial.aeval (R := K) x) =
      RingHom.ker (MvPolynomial.aeval (R := K) y)) :
    ∃ σ : ℂ ≃+* ℂ, Fixes σ K ∧ σ ∘ x = y := by
  obtain ⟨g,hg⟩ := ker_equiv (polynomialMap K x) (polynomialMap K y)
    (polynomialMap_surjective _ _) (polynomialMap_surjective _ _)
    (by rw [polynomialMap_ker,polynomialMap_ker,h])
  let F := adjoin K (range x)
  let G := adjoin K (range y)
  let R := Algebra.adjoin K (range x)
  let S := Algebra.adjoin K (range y)
  let e : F ≃ₐ[K] G := IsFractionRing.algEquivOfAlgEquiv g
  obtain ⟨σ,hσ⟩ := SEAC.Geo.extend_small (K := enlarge K (range x))
    (L := enlarge K (range y)) e.toRingEquiv (hK.enlarge hx)
  have hσ' (u : F) : σ u = (e u : ℂ) := hσ u
  refine ⟨σ,?_,?_⟩
  · intro t ht
    have he := hσ' (algebraMap K F (⟨t,ht⟩ : K))
    rw [e.commutes] at he
    exact he
  · funext i
    let p : MvPolynomial ι K := MvPolynomial.X i
    have he := hσ' (algebraMap R F (polynomialMap K x p))
    have e' (u : R) : e (algebraMap R F u) = algebraMap S G (g u) :=
      IsFractionRing.algEquivOfAlgEquiv_algebraMap g _
    rw [e',hg] at he
    change σ (MvPolynomial.aeval (R := K) x p) = MvPolynomial.aeval (R := K) y p at he
    simpa only [Function.comp_apply,p,MvPolynomial.aeval_X] using he

theorem sameKernel_orbit [Fintype ι] (hK : FiniteBase K)
    (h : RingHom.ker (MvPolynomial.aeval (R := K) x) =
      RingHom.ker (MvPolynomial.aeval (R := K) y)) :
    ∃ σ : ℂ ≃+* ℂ, Fixes σ K ∧ σ ∘ x = y :=
  sameKernel_orbit_of_finite hK ((td_range_le K x).trans_lt natCast_lt_aleph0) h

theorem Fixes.sameKernel {σ : ℂ ≃+* ℂ} (h : Fixes σ K) (x : ι → ℂ) :
    RingHom.ker (MvPolynomial.aeval (R := K) x) =
      RingHom.ker (MvPolynomial.aeval (R := K) (σ ∘ x)) := by
  have e : MvPolynomial.aeval (R := K) (σ ∘ x) =
      h.asAlg.toAlgHom.comp (MvPolynomial.aeval x) := by
    ext i
    rw [MvPolynomial.aeval_X,AlgHom.comp_apply,MvPolynomial.aeval_X]
    rfl
  rw [e]
  ext p
  rw [RingHom.mem_ker,RingHom.mem_ker,AlgHom.comp_apply]
  exact (map_eq_zero_iff h.asAlg.toAlgHom h.asAlg.injective).symm

theorem sameKernel_iff_orbit [Fintype ι] (hK : FiniteBase K) :
    RingHom.ker (MvPolynomial.aeval (R := K) x) =
      RingHom.ker (MvPolynomial.aeval (R := K) y) ↔
    ∃ σ : ℂ ≃+* ℂ, Fixes σ K ∧ σ ∘ x = y := by
  refine ⟨sameKernel_orbit hK,?_⟩
  rintro ⟨σ,hσ,rfl⟩
  exact hσ.sameKernel x

end SEAC.Flag
