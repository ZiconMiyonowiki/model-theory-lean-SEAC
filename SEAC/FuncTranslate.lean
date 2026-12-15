import SEAC.FuncInput

/-! Fixed multiplicative translations and fixed auxiliary generators. -/

open Polynomial
noncomputable section
namespace SEAC.Func

variable {ι κ η : Type}

lemma translated_root (p : Polynomial (MvPolynomial κ ℂ)) {a x : ℂ} (ha : a ≠ 0)
    (q : κ → ℚ) (hp : specialize q p ≠ 0) (hx : (specialize q p).eval (a * x) = 0) :
    let r := p.comp (C (MvPolynomial.C a) * X)
    specialize q r ≠ 0 ∧ (specialize q r).eval x = 0 := by
  have he : specialize q (p.comp (C (MvPolynomial.C a) * X)) =
      (specialize q p).comp (C a * X) := by simp [specialize, Polynomial.map_comp]
  dsimp only
  rw [he]
  refine ⟨?_, ?_⟩
  · intro h
    have h' := ((Polynomial.comp_eq_zero_iff.mp h).resolve_left hp).2
    have hd := congrArg Polynomial.natDegree h'
    rw [natDegree_C_mul_X a ha, natDegree_C] at hd
    exact one_ne_zero hd
  · simpa [eval_comp] using hx

/-- Strip any fixed nonzero coordinatewise translation before
examining the multiplicative relations. -/
theorem translated_family [Fintype ι] (P : Family κ) (a : ι → ℂ) :
    ∃ T : Family κ, ∀ (q : κ → ℚ) (x : ι → ℂ), (∀ i, a i ≠ 0) →
      (∀ i, IsRootIn P q (a i * x i)) → ∀ i, IsRootIn T q (x i) := by
  classical
  refine ⟨Finset.univ.biUnion (fun i => P.image (fun p =>
    p.comp (C (MvPolynomial.C (a i)) * X))), fun q x ha hx i => ?_⟩
  obtain ⟨p,hp,hn,he⟩ := hx i
  refine ⟨_, Finset.mem_biUnion.mpr
    ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨p,hp,rfl⟩⟩, ?_⟩
  exact translated_root p (ha i) q hn he

/-- Extend a parameter family by any fixed finite tuple of constants,
including the empty tuple. -/
theorem adjoin_fixed [Fintype η] (P : Family κ) (β : η → ℂ) :
    ∃ T : Family κ, ∀ (q : κ → ℚ) (x : ι → ℂ), (∀ i, IsRootIn P q (x i)) →
      ∀ i, IsRootIn T q (Sum.elim x β i) := by
  classical
  let r : η → Polynomial (MvPolynomial κ ℂ) := fun j => X - C (MvPolynomial.C (β j))
  refine ⟨P ∪ Finset.univ.image r, fun q x hx i => ?_⟩
  cases i with
  | inl i =>
    obtain ⟨p,hp,he⟩ := hx i
    exact ⟨p, Finset.mem_union_left _ hp, he⟩
  | inr j =>
    refine ⟨r j, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)), ?_⟩
    have he : specialize q (r j) = X - C (β j) := by simp [specialize, r]
    rw [he]
    exact ⟨X_sub_C_ne_zero _, by simp⟩

end SEAC.Func
