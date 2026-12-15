import SEAC.FlagTransport
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Classification

/-!
# Transitivity on transcendental elements over a coefficient field

Choose two transcendence bases containing the selected elements, match
the distinguished basis vectors, then extend to the algebraic closure.
-/

noncomputable section
namespace SEAC.Flag
open Set Cardinal
open scoped Classical

variable {K : Base} {x y : ℂ}

theorem basis_transport {ι κ : Type} {v : ι → ℂ} {w : κ → ℂ}
    (hv : IsTranscendenceBasis K v) (hw : IsTranscendenceBasis K w) (e : ι ≃ κ) :
    ∃ σ : ℂ ≃+* ℂ, Fixes σ K ∧ ∀ i, σ (v i) = w (e i) := by
  let P := Algebra.adjoin K (range v)
  let Q := Algebra.adjoin K (range w)
  have : IsAlgClosure P ℂ := IsAlgClosed.isAlgClosure_of_transcendence_basis v hv
  have : IsAlgClosure Q ℂ := IsAlgClosed.isAlgClosure_of_transcendence_basis w hw
  let f : P ≃ₐ[K] Q := hv.1.aevalEquiv.symm.trans
    ((MvPolynomial.renameEquiv K e).trans hw.1.aevalEquiv)
  let σ := IsAlgClosure.equivOfEquiv ℂ ℂ f.toRingEquiv
  have hσ (p : P) : σ (algebraMap P ℂ p) = algebraMap Q ℂ (f p) :=
    IsAlgClosure.equivOfEquiv_algebraMap _ _ _ _
  refine ⟨σ,?_,?_⟩
  · intro t ht
    have h := hσ (algebraMap K P (⟨t,ht⟩ : K))
    rw [f.commutes] at h
    exact h
  · intro i
    have h := hσ (hv.1.aevalEquiv (MvPolynomial.X i))
    change σ (algebraMap P ℂ _) = algebraMap Q ℂ
      (hw.1.aevalEquiv ((MvPolynomial.renameEquiv K e)
        (hv.1.aevalEquiv.symm (hv.1.aevalEquiv (MvPolynomial.X i))))) at h
    rw [AlgEquiv.symm_apply_apply] at h
    simpa only [P,Q,AlgebraicIndependent.algebraMap_aevalEquiv,
      MvPolynomial.aeval_X,MvPolynomial.renameEquiv_apply,MvPolynomial.rename_X] using h

theorem transport (hx : Transcendental K x) (hy : Transcendental K y) :
    ∃ σ : ℂ ≃+* ℂ, Fixes σ K ∧ σ x = y := by
  obtain ⟨s,hs,hx'⟩ := exists_isTranscendenceBasis_superset (s := {x}) (R := K)
    (algebraicIndependent_unique_type_iff.mpr hx)
  obtain ⟨t,ht,hy'⟩ := exists_isTranscendenceBasis_superset (s := {y}) (R := K)
    (algebraicIndependent_unique_type_iff.mpr hy)
  obtain ⟨e⟩ := Cardinal.eq.mp (hx'.cardinalMk_eq_trdeg.trans hy'.cardinalMk_eq_trdeg.symm)
  let i : s := ⟨x,hs (mem_singleton _)⟩
  let j : t := ⟨y,ht (mem_singleton _)⟩
  obtain ⟨σ,hσ,he⟩ := basis_transport hx' hy' (e.trans (Equiv.swap (e i) j))
  have h := he i
  rw [Equiv.trans_apply,Equiv.swap_apply_left] at h
  exact ⟨σ,hσ,h⟩

end SEAC.Flag
