import SEAC.FuncSubstitute

/-! The affine-position specialization used in the direction argument. -/

open Polynomial
noncomputable section
namespace SEAC.Func

variable {σ κ η : Type} [Fintype κ] [Fintype η]

/-- The three blocks encode the slopes, fixed-constant coefficients,
and the rational period coefficient in each coordinate. -/
abbrev Labels (σ κ η : Type) := σ × (κ ⊕ η ⊕ Unit)

def affinePosition (a : η → ℂ) (τ : ℂ) (q : Labels σ κ η → ℚ) (x : κ → ℂ) (i : σ) : ℂ :=
  (∑ j, x j * (q (i,.inl j) : ℂ)) +
    (∑ l, a l * (q (i,.inr (.inl l)) : ℂ)) + τ * (q (i,.inr (.inr ())) : ℂ)

def affineChart (a : η → ℂ) (τ : ℂ) (i : σ) : Charts κ (Labels σ κ η) :=
  (∑ j : κ, MvPolynomial.X j * MvPolynomial.C (MvPolynomial.X (i,.inl j))) +
    (∑ l, MvPolynomial.C (MvPolynomial.C (a l) * MvPolynomial.X (i,.inr (.inl l)))) +
      MvPolynomial.C (MvPolynomial.C τ * MvPolynomial.X (i,.inr (.inr ())))

lemma position_affine (a : η → ℂ) (τ : ℂ) (q : Labels σ κ η → ℚ) (x : κ → ℂ) :
    position (affineChart a τ) q x = affinePosition a τ q x := by
  funext i
  simp [position, affineChart, affinePosition, evalFree, evalQ]

/-- An identity on the whole affine plane produces one of finitely many
equations in the rational data. The rank and the auxiliary parameter set
may be zero. In particular κ can be the subtype of any pivot finset. -/
theorem affine_family (P : Family σ) (a : η → ℂ) (τ : ℂ) :
    ∃ T : Family (Labels σ κ η), ∀ (q : Labels σ κ η → ℚ) (y : ℂ),
      (∃ p ∈ P, (∃ x, p.map (MvPolynomial.eval (affinePosition a τ q x)) ≠ 0) ∧
        ∀ x, (p.map (MvPolynomial.eval (affinePosition a τ q x))).eval y = 0) →
      IsRootIn T q y := by
  obtain ⟨T,hT⟩ := polynomial_family P (affineChart (κ := κ) a τ)
  refine ⟨T, ?_⟩
  simp_rw [position_affine] at hT
  exact hT

end SEAC.Func
