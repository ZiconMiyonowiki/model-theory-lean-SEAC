import SEAC.FuncAffine
import SEAC.FuncTranslate
import SEAC.FuncDenominator

/-! Combined arithmetic outputs for a moving affine plane. -/

open Polynomial
noncomputable section
namespace SEAC.Func

variable {σ κ η ι μ : Type} [Fintype κ] [Fintype η] [Fintype ι] [Fintype μ]

/-- Algebraic determination of a translated tuple along the whole affine
plane. Each coordinate may use a different polynomial and a different
point of nonvanishing. -/
def Along (P : Family σ) (a : η → ℂ) (τ : ℂ) (δ : ι → ℂ)
    (q : Labels σ κ η → ℚ) (y : ι → ℂ) : Prop :=
  ∀ i, ∃ p ∈ P, (∃ x, p.map (MvPolynomial.eval (affinePosition a τ q x)) ≠ 0) ∧
    ∀ x, (p.map (MvPolynomial.eval (affinePosition a τ q x))).eval (δ i * y i) = 0

theorem position_family (P : Family σ) (a : η → ℂ) (τ : ℂ) (δ : ι → ℂ) (β : μ → ℂ) :
    ∃ T : Family (Labels σ κ η), ∀ (q : Labels σ κ η → ℚ) (y : ι → ℂ),
      (∀ i, δ i ≠ 0) → Along P a τ δ q y → ∀ j, IsRootIn T q (Sum.elim y β j) := by
  obtain ⟨T,ht⟩ := affine_family (κ := κ) P a τ
  obtain ⟨U,hu⟩ := translated_family T δ
  obtain ⟨V,hv⟩ := adjoin_fixed (ι := ι) U β
  exact ⟨V, fun q y hd hy => hv q y (hu q y hd (fun i => ht q _ (hy i)))⟩

/-- For every allowed affine position, one of finitely many integral bases
describes the complete algebraic relation lattice. The same data also bound
the denominator of every residual rational period, with no restriction on
the size of the integer row witnessing that period. -/
theorem position_bounds [Fintype σ] (P : Family σ) (a : η → ℂ) (τ : ℂ)
    (δ : ι → ℂ) (β : μ → ℂ) :
    ∃ T : Finset (Finset (ι ⊕ μ → ℤ)), ∃ D N : ℕ, 0 < N ∧
      ∀ (H : ℕ) (q : Labels σ κ η → ℚ) (y : ι → ℂ), HeightLE q H →
      (∀ i, δ i ≠ 0) → (∀ i, y i ≠ 0) → (∀ j, β j ≠ 0) → Along P a τ δ q y →
      (∃ B ∈ T, LinearIndependent ℤ (Subtype.val : B → (ι ⊕ μ → ℤ)) ∧
        (∀ m, IsAlgebraic ℚ (mon (Sum.elim y β) m) ↔
          m ∈ Submodule.span ℤ (B : Set (ι ⊕ μ → ℤ))) ∧
        ∀ b ∈ B, Controlled H D (mon (Sum.elim y β) b)) ∧
      ∀ (m : ι ⊕ μ → ℤ) (e : ℕ) (r : ℚ),
        mon (Sum.elim y β) m = Complex.exp ((e : ℂ) * (r : ℂ) * (2 * Real.pi * Complex.I)) →
          r.den ∣ N * e := by
  obtain ⟨V,hv⟩ := position_family (κ := κ) P a τ δ β
  obtain ⟨T,D,ht⟩ := basis_with (ι := ι ⊕ μ) (fun p => IsAlgClosed.splits p) V
  obtain ⟨N,hN,hn⟩ := uniform_denominator (ι := ι ⊕ μ) V
  refine ⟨T,D,N,hN,fun H q y hq hd hy hb he => ?_⟩
  have hne : ∀ i, Sum.elim y β i ≠ 0 := by
    rintro (i|j)
    · exact hy i
    · exact hb j
  have hh := hv q y hd he
  exact ⟨ht H q _ hq hne hh, hn q _ hne hh⟩

end SEAC.Func
