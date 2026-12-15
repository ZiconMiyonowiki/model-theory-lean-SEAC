import SEAC.Rank
import SEAC.ComplexField
import EAC21.Zariski

/-!
# Finite fields of definition and specialization

Only finitely many coefficients are needed to describe either the locus
or the algebraic dependence of each subfamily of a fixed finite tuple.
-/

noncomputable section
namespace SEAC.Geo
open Cardinal MvPolynomial
open scoped Classical

variable {ι : Type} {K : Base ℂ}

theorem descend {P : MvPolynomial ι ℂ} (h : (P.coeffs : Set ℂ) ⊆ K) :
    ∃ Q : MvPolynomial ι K, map (algebraMap K ℂ) Q = P :=
  mem_range_map_iff_coeffs_subset.mpr fun c hc => ⟨⟨c, h hc⟩, rfl⟩

theorem fixed_eval (φ : ℂ →+* ℂ) (fix : ∀ c ∈ K, φ c = c) (z : ι → ℂ)
    {P : MvPolynomial ι ℂ} (h : (P.coeffs : Set ℂ) ⊆ K) :
    eval (φ ∘ z) P = φ (eval z P) := by
  obtain ⟨Q, rfl⟩ := descend h
  have e : φ.comp (algebraMap K ℂ) = algebraMap K ℂ := by ext x; exact fix x x.2
  rw [eval₂_comp, eval₂_map, e, eval_map]

/-- A finite coefficient set suffices to preserve all the equations of a
locus under any specialization fixing those coefficients. -/
theorem field_of_definition [Fintype ι] (V : Set (ι → ℂ)) :
    ∃ S : Set ℂ, S.Finite ∧ ∀ (φ : ℂ →+* ℂ), (∀ c ∈ S, φ c = c) →
      ∀ (z : ι → ℂ), z ∈ V → φ ∘ z ∈ EAC21.ZarClosure V := by
  let I := vanishingIdeal ℂ V
  obtain ⟨t, ht⟩ := IsNoetherian.noetherian I
  let S := ⋃ P ∈ t, (P.coeffs : Set ℂ)
  refine ⟨S, t.finite_toSet.biUnion (fun P _ => P.coeffs.finite_toSet), ?_⟩
  intro φ hφ z hz
  have hfix {P : MvPolynomial ι ℂ} (hp : P ∈ t) :
      eval (φ ∘ z) P = φ (eval z P) := by
    have H : (P.coeffs : Set ℂ) ⊆ S := by
      intro x hx; exact Set.mem_iUnion.mpr ⟨P, Set.mem_iUnion.mpr ⟨hp, hx⟩⟩
    have he : map φ P = P := by
      ext d
      rw [coeff_map]
      by_cases h : P.coeff d = 0
      · rw [h, map_zero]
      exact hφ _ (H (by exact Finset.mem_image.mpr ⟨d, mem_support_iff.mpr h, rfl⟩))
    rw [eval₂_comp, ← eval_map, he]
  have hi : I ≤ RingHom.ker (eval (φ ∘ z)) := by
    rw [← ht]
    refine Ideal.span_le.mpr fun P hp => RingHom.mem_ker.mpr ?_
    have hm : P ∈ I := ht ▸ (Ideal.subset_span hp : P ∈ Ideal.span (↑t : Set (MvPolynomial ι ℂ)))
    rw [hfix hp, EAC21.mem_poly_ideal.mp hm z hz, map_zero]
  intro P hP
  rw [aeval_eq_eval]
  exact RingHom.mem_ker.mp (hi hP)

set_option maxHeartbeats 800000 in
/-- Only finitely many equations are needed to bound the rank of every
point of an affine locus over any extension of a fixed parameter set. -/
theorem rank_parameters [Fintype ι] {F : Type} [Field F] [Algebra ℂ F]
    (x : ι → F) (V : Set (ι → ℂ))
    (h : ∀ P : MvPolynomial ι ℂ, aeval x P = 0 → ∀ z ∈ V, eval z P = 0) :
    ∃ S : Set ℂ, S.Finite ∧ ∀ (K : Base ℂ), S ⊆ K → ∀ z ∈ V,
      td K (Set.range z) ≤ Algebra.trdeg ℂ (IntermediateField.adjoin ℂ (Set.range x)) := by
  have witness (s : Set ι) : ∃ P : MvPolynomial s ℂ,
      ¬ AlgebraicIndependent ℂ (x ∘ (Subtype.val : s → ι)) →
      aeval (x ∘ (Subtype.val : s → ι)) P = 0 ∧ P ≠ 0 := by
    by_cases hi : AlgebraicIndependent ℂ (x ∘ (Subtype.val : s → ι))
    · exact ⟨0, fun hh => (hh hi).elim⟩
    rw [algebraicIndependent_iff] at hi
    push Not at hi
    obtain ⟨P,hP,hP'⟩ := hi
    exact ⟨P, fun _ => ⟨hP,hP'⟩⟩
  choose P hP using witness
  refine ⟨⋃ s, ((P s).coeffs : Set ℂ), Set.finite_iUnion (fun s =>
    (P s).coeffs.finite_toSet), ?_⟩
  intro K hK z hz
  obtain ⟨u,i,hi,he⟩ := EAC21.Arc.basis_from_generators K z
  let s := Set.range i
  have hz' : AlgebraicIndependent K (z ∘ (Subtype.val : s → ι)) := by
    let e : u ≃ s := Equiv.ofInjective i (Function.Injective.of_comp hi.injective)
    have e' : (z ∘ i) ∘ e.symm = z ∘ (Subtype.val : s → ι) := by
      funext j
      exact congrArg z (congrArg Subtype.val (e.apply_symm_apply j))
    exact e' ▸ hi.comp e.symm e.symm.injective
  have hx' : AlgebraicIndependent ℂ (x ∘ (Subtype.val : s → ι)) := by
    by_contra hn
    obtain ⟨hp,hne⟩ := hP s hn
    have h0 := h (rename (Subtype.val : s → ι) (P s)) (by rwa [aeval_rename]) z hz
    rw [← aeval_eq_eval, aeval_rename, aeval_eq_eval] at h0
    obtain ⟨Q, hQ⟩ := descend (P := P s) (K := K) fun _ hc => hK (Set.mem_iUnion.mpr ⟨s,hc⟩)
    rw [← hQ, eval_map] at h0
    have := algebraicIndependent_iff.mp hz' Q h0
    exact hne (by rw [← hQ,this,map_zero])
  let y : u → IntermediateField.adjoin ℂ (Set.range x) :=
    fun a => ⟨x (i a), IntermediateField.subset_adjoin _ _ ⟨_,rfl⟩⟩
  have hy : AlgebraicIndependent ℂ y :=
    AlgebraicIndependent.of_comp (IntermediateField.adjoin ℂ (Set.range x)).val (hx'.comp (Set.rangeFactorization i)
      (Set.rangeFactorization_injective.mpr (Function.Injective.of_comp hi.injective)))
  exact he.symm.le.trans hy.cardinalMk_le_trdeg

end SEAC.Geo
