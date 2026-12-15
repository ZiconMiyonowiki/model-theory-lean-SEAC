import SEAC.Statement

/-!
# A second copy of a tuple over complex coefficients

Starting with an abstract tuple in ℂ over K, move a chosen independent
family to variables over ℂ and extend the resulting map algebraically.
This is an algebraic construction. No preservation of exp is asserted.
-/

noncomputable section
namespace SEAC.Geo
open MvPolynomial Cardinal

variable {K : Base ℂ} {ι : Type}

theorem fresh_variables (ι : Type) :
    ∃ (F : Type) (_ : Field F) (_ : IsAlgClosed F) (_ : Algebra ℂ F) (u : ι → F),
      AlgebraicIndependent ℂ u := by
  let B := MvPolynomial ι ℂ
  let L := FractionRing B
  let F := AlgebraicClosure L
  let f := IsScalarTower.toAlgHom ℂ B L
  let g := IsScalarTower.toAlgHom ℂ L F
  have hf : Function.Injective f := IsFractionRing.injective B L
  have hg : Function.Injective g := (algebraMap L F).injective
  exact ⟨F,inferInstance,inferInstance,inferInstance,g ∘ f ∘ X,
    ((algebraicIndependent_X ι ℂ).map (f := f) hf.injOn).map (f := g) hg.injOn⟩

theorem extend_embedding {R F : Type} [CommRing R] [IsDomain R] [Field F] [IsAlgClosed F]
    [Algebra R ℂ] [Module.IsTorsionFree R ℂ] [Algebra.IsAlgebraic R ℂ]
    (g : R →+* F) (hg : Function.Injective g) :
    ∃ f : ℂ →+* F, ∀ r : R, f (algebraMap R ℂ r) = g r := by
  let : Algebra R F := g.toAlgebra
  have : Module.IsTorsionFree R F := (Module.isTorsionFree_iff_algebraMap_injective).mpr hg
  let e : ℂ →ₐ[R] F := IsAlgClosed.lift
  exact ⟨e.toRingHom,e.commutes⟩

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 90000 in
theorem move_basis {b : ι → ℂ} (hb : IsTranscendenceBasis K b)
    {F : Type} [Field F] [IsAlgClosed F] [Algebra ℂ F] {u : ι → F}
    (hu : AlgebraicIndependent ℂ u) :
    ∃ f : ℂ →+* F, (∀ c ∈ K, f c = algebraMap ℂ F c) ∧ ∀ i, f (b i) = u i := by
  have hi : AlgebraicIndependent K u := hu.restrictScalars (algebraMap K ℂ).injective
  let S := Algebra.adjoin K (Set.range b)
  let φ : S →ₐ[K] F := (aeval u).comp hb.1.aevalEquiv.symm.toAlgHom
  have hφ : Function.Injective φ := by
    intro r s he
    apply hb.1.aevalEquiv.symm.injective
    exact (show Function.Injective (aeval (R := K) u) from hi) he
  have := hb.isAlgebraic
  obtain ⟨f,hf⟩ := extend_embedding φ.toRingHom hφ
  have he (s : S) : f (algebraMap S ℂ s) = φ s := hf s
  refine ⟨f,?_,?_⟩
  · intro c hc
    have H := he (algebraMap K S ⟨c,hc⟩)
    rw [← IsScalarTower.algebraMap_apply, AlgHom.commutes] at H
    exact H
  · intro i
    have H := he (hb.1.aevalEquiv (X i))
    change f (algebraMap (Algebra.adjoin K (Set.range b)) ℂ _) =
      aeval u (hb.1.aevalEquiv.symm (hb.1.aevalEquiv (X i))) at H
    rw [hb.1.algebraMap_aevalEquiv, aeval_X, AlgEquiv.symm_apply_apply, aeval_X] at H
    exact H

theorem fresh_embedding {x : ι → ℂ} (hx : AlgebraicIndependent K x) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra ℂ F) (f : ℂ →+* F),
      (∀ c ∈ K, f c = algebraMap ℂ F c) ∧ AlgebraicIndependent ℂ (f ∘ x) := by
  have h : AlgebraicIndepOn K id (Set.range x) :=
    (algebraicIndependent_subtype_range hx.injective).mpr hx
  obtain ⟨s,hs,hb⟩ := exists_isTranscendenceBasis_superset h
  obtain ⟨F, _, _, _, u, hu⟩ := fresh_variables s
  obtain ⟨f,hf,he⟩ := move_basis hb hu
  let e (i : ι) : s := ⟨x i,hs (Set.mem_range_self i)⟩
  have hE : f ∘ x = u ∘ e := funext fun i => he (e i)
  exact ⟨F,inferInstance,inferInstance,f,hf,by
    rw [hE]
    exact hu.comp e (fun _ _ hij => hx.injective (congrArg Subtype.val hij))⟩

end SEAC.Geo
