import SEAC.Model

/-!
# Transport of a generic point

The upper and lower bounds use a single finite set of coefficients. This
lets us read off the dimensions of *all* projections at the chosen point.
-/

noncomputable section
namespace SEAC.Geo
open Cardinal MvPolynomial
open scoped Classical
variable {ι : Type} {F : Type} [Field F] [Algebra ℂ F]

/-- A finite coefficient set suffices to preserve all the equations of a
locus under any specialization fixing those coefficients. -/
theorem Realizes.parameters [Fintype ι] {V : Set (ι → ℂ)} {x : ι → F}
    (h : Realizes V x) :
    ∃ S : Set ℂ, S.Finite ∧ ∀ (f : F →+* ℂ), (∀ c ∈ S, f (algebraMap ℂ F c) = c) →
      f ∘ x ∈ EAC21.ZarClosure V := by
  let I := vanishingIdeal ℂ V
  obtain ⟨t, ht⟩ := IsNoetherian.noetherian I
  let S := ⋃ P ∈ t, (P.coeffs : Set ℂ)
  refine ⟨S, t.finite_toSet.biUnion (fun P _ => P.coeffs.finite_toSet), ?_⟩
  intro f hφ
  let φ := f.comp (algebraMap ℂ F)
  have hfix {P : MvPolynomial ι ℂ} (hp : P ∈ t) :
      eval (f ∘ x) P = f (aeval x P) := by
    have H : (P.coeffs : Set ℂ) ⊆ S := by
      intro x hx; exact Set.mem_iUnion.mpr ⟨P, Set.mem_iUnion.mpr ⟨hp, hx⟩⟩
    have he : map φ P = P := by
      ext d
      rw [coeff_map]
      by_cases h : P.coeff d = 0
      · rw [h, map_zero]
      exact hφ _ (H (by exact Finset.mem_image.mpr ⟨d, mem_support_iff.mpr h, rfl⟩))
    rw [aeval_def, eval₂_comp_left, ← eval_map]
    exact congrArg (eval (f ∘ x)) he.symm
  have hi : I ≤ RingHom.ker (eval (f ∘ x)) := by
    rw [← ht]
    refine Ideal.span_le.mpr fun P hp => RingHom.mem_ker.mpr ?_
    have hm : P ∈ I := ht ▸ (Ideal.subset_span hp : P ∈ Ideal.span (↑t : Set (MvPolynomial ι ℂ)))
    rw [hfix hp, (h P).mpr (EAC21.mem_poly_ideal.mp hm), map_zero]
  intro P hP
  rw [aeval_eq_eval]
  exact RingHom.mem_ker.mp (hi hP)


/-- A point in the original locus, generic over every allowed parameter field,
can carry arbitrary additional conditions coming from the function field. -/
theorem Realizes.specialize [Fintype ι] {V : Set (ι → ℂ)} {x : ι → F}
    (h : Realizes V x) (hF : Algebra.trdeg ℂ F < ℵ₀) :
    ∃ S : Set ℂ, S.Finite ∧ ∀ (K : Base ℂ), Algebra.trdeg ℚ K < ℵ₀ → S ⊆ K →
      ∃ (f : F →+* ℂ), (∀ c ∈ K, f (algebraMap ℂ F c) = c) ∧
        f ∘ x ∈ EAC21.ZarClosure V ∧
        (f ∘ x ∈ V → ∀ T : Set ℂ, T ⊆ extend K (Set.range (f ∘ x)) →
          td K T = td (constants f) T) := by
  obtain ⟨S, hs, H⟩ := h.parameters
  obtain ⟨T, ht, J⟩ := rank_parameters x V (fun P => (h P).mp)
  refine ⟨S ∪ T, hs.union ht, ?_⟩
  intro K hk hK
  obtain ⟨f,hf⟩ := embed_complex F hF K hk
  have hle := le_constants hf
  refine ⟨f, hf, H f (fun c hc => hf c (hK (.inl hc))), ?_⟩
  intro hx U hu
  refine td_preserved hle hu (td_finite K (Set.finite_range _)) ?_
  refine le_antisymm ?_ (td_anti hle _)
  rw [constants_td]
  exact J K (fun _ hc => hK (.inr hc)) _ hx

/-- A convenient form for arbitrary embeddings of a subvariety. -/
theorem Realizes.eval_iff {V : Set (ι → ℂ)} {x : ι → F} (h : Realizes V x)
    (P : MvPolynomial ι ℂ) :
    aeval x P = 0 ↔ P ∈ vanishingIdeal ℂ V :=
  (h P).trans EAC21.mem_poly_ideal.symm

end SEAC.Geo
