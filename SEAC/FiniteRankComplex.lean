import SEAC.FiniteRankLevels
import SEAC.FiniteRankFibers

/-!
# Arbitrary coefficient fields and the geometric principal open

The locus is specified over K. Its principal open may be specified over
ℂ. Nonemptiness is witnessed by a K-conjugate of the given generic tuple,
even when the finite list of excluded levels contains values outside K.
-/

noncomputable section
namespace SEAC.FiniteRank
open Geo MvPolynomial
open scoped Classical

variable {ι : Type} [Fintype ι] {K : Flag.Base} {x y : ι → ℂ}

theorem move_off_finite {t : ℂ} (ht : Transcendental K t) (T : Finset ℂ) :
    ∃ σ : ℂ ≃+* ℂ, Flag.Fixes σ K ∧ σ t ∉ T := by
  let f := fun n : ℕ => t + (n : ℂ)
  have hf : Function.Injective f := by
    intro m n h
    exact_mod_cast add_left_cancel (show t + (m : ℂ) = t + n from h)
  obtain ⟨n,hn⟩ : ∃ n, f n ∉ T := by
    by_contra! h
    exact Set.infinite_range_of_injective hf (T.finite_toSet.subset (Set.range_subset_iff.mpr h))
  have hu : Transcendental K (f n) := by
    intro ha
    apply ht
    have hn' : IsAlgebraic K (n : ℂ) := by
      simpa using (isAlgebraic_algebraMap (A := ℂ) (n : K))
    simpa [f] using ha.sub hn'
  obtain ⟨σ,hσ,he⟩ := Flag.transport ht hu
  exact ⟨σ,hσ,he.symm ▸ hn⟩

omit [Fintype ι] in
theorem OpenAt.conjugate {P : Eqn K ι} (hp : OpenAt x y P)
    {σ : ℂ ≃+* ℂ} (h : Flag.Fixes σ K) : OpenAt (σ ∘ x) (σ ∘ y) P := by
  have he : Sum.elim (σ ∘ x) (σ ∘ y) = σ ∘ Sum.elim x y := by
    funext i
    cases i <;> rfl
  intro h₀
  rw [he] at h₀
  exact hp ((h.sameKernel (Sum.elim x y)).ge h₀)

abbrev ComplexEqn (ι : Type) := MvPolynomial (ι ⊕ ι) ℂ

def complexify (P : Eqn K ι) : ComplexEqn ι := MvPolynomial.map (algebraMap K ℂ) P

omit [Fintype ι] in
theorem complexify_eval (P : Eqn K ι) (x y : ι → ℂ) :
    eval (Sum.elim x y) (complexify P) = aeval (Sum.elim x y) P := by
  rw [complexify,eval_map,aeval_def]

variable [Nonempty ι] {A : Submodule ℚ ℂ}

theorem dependent_complex (g : Gunaydin) (l : LaurentI) (hA : GoodSpace A)
    (hy : ∀ i, y i ≠ 0) (hf : Flag.Free K x y) (hi : ¬ AlgebraicIndependent K y) :
    ∃ (P : ComplexEqn ι) (σ : ℂ ≃+* ℂ), Flag.Fixes σ K ∧
      eval (Sum.elim (σ ∘ x) (σ ∘ y)) P ≠ 0 ∧
      ∀ z, models K x y z (Complex.exp ∘ z) → (∀ i, z i ∈ A) →
        eval (Sum.elim z (Complex.exp ∘ z)) P = 0 := by
  obtain ⟨P,d,e,T,hP,hd,h⟩ := finite_levels g l hA hy hi x
  obtain ⟨σ,hσ,ht⟩ := move_off_finite (hf _ hd).2 T
  have hy' (i : ι) : (σ ∘ y) i ≠ 0 := (map_ne_zero_iff _ σ.injective).mpr (hy i)
  have hne (c : (⊤ : Flag.Base)) (hc : (c : ℂ) ∈ T) :
      Flag.rowMul (σ ∘ y) (pureWeight d - pureWeight e) ≠ c := by
    rw [Flag.rowMul_map]
    exact fun he => ht (he.symm ▸ hc)
  obtain ⟨Q,hQ,h'⟩ := remove_levels ⊤ d e T (σ ∘ x) hy' hne
  refine ⟨complexify P * complexify Q,σ,hσ,?_,fun z hz ha => ?_⟩
  · rw [map_mul,complexify_eval,complexify_eval]
    exact mul_ne_zero (hP.conjugate hσ) hQ
  · rw [map_mul,complexify_eval,complexify_eval]
    by_contra hn
    have hn' := mul_ne_zero_iff.mp hn
    exact h' z (Complex.exp ∘ z) (fun _ => Complex.exp_ne_zero _) hn'.2
      IntermediateField.mem_top (h z ⟨hz,hn'.1⟩ ha)

/-- Article 102, §1, with complex coefficients on the nonempty principal
open and no incidence condition between K and the rational space A. -/
theorem cover_complex (g : Gunaydin) (l₁ : LaurentI) (l₂ : LaurentII)
    (hK : Flag.FiniteBase K) (hA : GoodSpace A) (hy : ∀ i, y i ≠ 0)
    (hf : Flag.Free K x y) (hs : Flag.Strict K x y)
    (hd : Flag.dim K x y ⊤ = Fintype.card ι) :
    ∃ (P : ComplexEqn ι) (σ : ℂ ≃+* ℂ) (T : ℕ → Finset (ι → ℂ)),
      Flag.Fixes σ K ∧ eval (Sum.elim (σ ∘ x) (σ ∘ y)) P ≠ 0 ∧
      Polylog (fun R => (T R).card) ∧ ∀ (R : ℕ) z, models K x y z (Complex.exp ∘ z) →
        eval (Sum.elim z (Complex.exp ∘ z)) P ≠ 0 → (∀ i, z i ∈ A) → ‖z‖ ≤ R → z ∈ T R := by
  by_cases hi : AlgebraicIndependent K y
  · obtain ⟨P,T,hP,hT,h⟩ := dominant g l₂ hK hA hy hf hs hd hi
    refine ⟨complexify P,RingEquiv.refl _,T,fun _ _ => rfl,?_,hT,fun R z hz ho => ?_⟩
    · rw [complexify_eval]
      exact hP
    · rw [complexify_eval] at ho
      exact h R z ⟨hz,ho⟩
  · obtain ⟨P,σ,hσ,hP,h⟩ := dependent_complex g l₁ hA hy hf hi
    exact ⟨P,σ,fun _ => ∅,hσ,hP,⟨0,0,fun _ => by simp⟩,
      fun _ z hz ho ha _ => (ho (h z hz ha)).elim⟩

end SEAC.FiniteRank
