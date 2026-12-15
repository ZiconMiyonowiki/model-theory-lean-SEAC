import SEAC.FuncPosition

/-! Transcendental constant elimination and coefficient bounds
for multiplicative relations with rational parameters. -/

open Polynomial
noncomputable section
namespace SEAC.Func

/-- Uniform elimination for arbitrary fixed complex coefficients.
The table generates *all integral rows* with algebraic product as a
ℤ-module. Each generator gives an algebraic number with the indicated
integer polynomial, uniformly over all rational specializations. -/
theorem uniform {ι κ : Type} [Fintype ι] (P : Finset (Polynomial (MvPolynomial κ ℂ))) :
    ∃ T : Finset (Finset (ι → ℤ)), ∃ D : ℕ, ∀ (H : ℕ) (q : κ → ℚ) (y : ι → ℂ),
      (∀ j, (q j).num.natAbs ≤ H ∧ (q j).den ≤ H) →
      (∀ i, y i ≠ 0) →
      (∀ i, ∃ p ∈ P, p.map (MvPolynomial.eval (fun j => (q j : ℂ))) ≠ 0 ∧
        (p.map (MvPolynomial.eval (fun j => (q j : ℂ)))).eval (y i) = 0) →
      ∃ B ∈ T, (∀ m : ι → ℤ, IsAlgebraic ℚ (∏ i, y i ^ (m i : ℤ)) ↔
        m ∈ Submodule.span ℤ (B : Set (ι → ℤ))) ∧
        ∀ b ∈ B, ∃ f : ℤ[X], f ≠ 0 ∧ f.natDegree ≤ D ∧
          (∀ j, (f.coeff j).natAbs ≤ (H+2)^D) ∧ f.aeval (∏ i, y i ^ b i) = 0 :=
  uniform_with (ι := ι) (fun p => IsAlgClosed.splits p) P

/-- The tables may be chosen to consist of integral bases. -/
theorem uniform_basis {ι κ : Type} [Fintype ι] (P : Finset (Polynomial (MvPolynomial κ ℂ))) :
    ∃ T : Finset (Finset (ι → ℤ)), ∃ D : ℕ, ∀ (H : ℕ) (q : κ → ℚ) (y : ι → ℂ),
      (∀ j, (q j).num.natAbs ≤ H ∧ (q j).den ≤ H) →
      (∀ i, y i ≠ 0) →
      (∀ i, ∃ p ∈ P, p.map (MvPolynomial.eval (fun j => (q j : ℂ))) ≠ 0 ∧
        (p.map (MvPolynomial.eval (fun j => (q j : ℂ)))).eval (y i) = 0) →
      ∃ B ∈ T, LinearIndependent ℤ (Subtype.val : B → (ι → ℤ)) ∧
        (∀ m : ι → ℤ, IsAlgebraic ℚ (∏ i, y i ^ (m i : ℤ)) ↔
        m ∈ Submodule.span ℤ (B : Set (ι → ℤ))) ∧
        ∀ b ∈ B, ∃ f : ℤ[X], f ≠ 0 ∧ f.natDegree ≤ D ∧
          (∀ j, (f.coeff j).natAbs ≤ (H+2)^D) ∧ f.aeval (∏ i, y i ^ b i) = 0 :=
  basis_with (ι := ι) (fun p => IsAlgClosed.splits p) P

end SEAC.Func
