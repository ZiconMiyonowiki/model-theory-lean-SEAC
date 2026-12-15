import SEAC.FuncSections

/-! Substituting a polynomial family of affine or nonlinear sets. -/

open Polynomial
noncomputable section
namespace SEAC.Func

variable {σ κ ρ : Type}

def position (z : σ → Charts κ ρ) (q : ρ → ℚ) (x : κ → ℂ) (i : σ) : ℂ :=
  evalFree q x (z i)

def substitute (z : σ → Charts κ ρ) : MvPolynomial σ ℂ →+* Charts κ ρ :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C) z

lemma eval_substitute (z : σ → Charts κ ρ) (q : ρ → ℚ) (x : κ → ℂ)
    (p : MvPolynomial σ ℂ) :
    evalFree q x (substitute z p) = MvPolynomial.eval (position z q x) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [evalFree, substitute, MvPolynomial.eval₂Hom_C, evalQ]
  | add p r hp hr => rw [map_add, map_add, map_add, hp, hr]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp, MvPolynomial.eval_X]
    rw [substitute, MvPolynomial.eval₂Hom_X']
    rfl

def sectionData (z : σ → Charts κ ρ) (p : Polynomial (MvPolynomial σ ℂ)) :
    Fin (p.natDegree + 1) → Charts κ ρ :=
  fun i => substitute z (p.coeff i.val)

lemma substitute_root (z : σ → Charts κ ρ) (p : Polynomial (MvPolynomial σ ℂ))
    {q : ρ → ℚ} {y : ℂ}
    (hn : ∃ x, p.map (MvPolynomial.eval (position z q x)) ≠ 0)
    (h : ∀ x, (p.map (MvPolynomial.eval (position z q x))).eval y = 0) :
    IsRootIn (sectionTable (sectionData z p)) q y := by
  apply section_root
  · obtain ⟨x,hx⟩ := hn
    by_contra! hz
    apply hx
    ext i
    rw [coeff_map, coeff_zero]
    by_cases hi : i < p.natDegree + 1
    · have he := hz ⟨i, hi⟩ x
      rw [sectionData, eval_substitute] at he
      exact he
    rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
  · intro x
    simp only [sectionData, eval_substitute]
    have he := h x
    rw [eval_map, eval₂_eq_sum_range, ← Fin.sum_univ_eq_sum_range] at he
    exact he

/-- The same fixed coefficient table applies to every specialization and
every free-variable set. The point witnessing nonvanishing may vary. -/
theorem polynomial_family (P : Family σ) (z : σ → Charts κ ρ) :
    ∃ T : Family ρ, ∀ (q : ρ → ℚ) (y : ℂ),
      (∃ p ∈ P, (∃ x, p.map (MvPolynomial.eval (position z q x)) ≠ 0) ∧
        ∀ x, (p.map (MvPolynomial.eval (position z q x))).eval y = 0) →
      IsRootIn T q y := by
  classical
  refine ⟨P.biUnion (fun p => sectionTable (sectionData z p)), ?_⟩
  rintro q y ⟨p,hp,hn,h⟩
  obtain ⟨f,hf,he⟩ := substitute_root z p hn h
  exact ⟨f, Finset.mem_biUnion.mpr ⟨p,hp,hf⟩, he⟩

end SEAC.Func
