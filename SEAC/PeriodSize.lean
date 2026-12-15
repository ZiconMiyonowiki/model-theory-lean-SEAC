import SEAC.Unwrap

/-!
# Bounding the remaining period numerator

The period can be large, but after the nonperiodic coefficients have
been shortened the ordinary Archimedean norm controls its numerator.
-/

noncomputable section
namespace SEAC.Pos

theorem norm_period : 1 ≤ ‖Rel.tau‖ := by
  rw [Rel.tau,norm_mul,norm_mul,Complex.norm_real,Complex.norm_I,
    Real.norm_of_nonneg Real.pi_pos.le]
  rw [show ‖(2 : ℂ)‖ = 2 by norm_num]
  linarith [Real.two_le_pi]

theorem norm_zsmul (a : ℤ) (z : ℂ) : ‖a • z‖ = (a.natAbs : ℝ) * ‖z‖ := by
  rw [zsmul_eq_mul,norm_mul,Complex.norm_intCast]
  simp

variable {κ : Type} [Fintype κ] {u : κ → ℂ} {x : ℂ}
  {q : κ → ℚ} {r : ℚ} {N M : ℕ}

theorem row_bound {c : κ → ℤ} (hc : ∀ j, (c j).natAbs ≤ N) (hu : ∀ j, ‖u j‖ ≤ M) :
    ‖Rel.row c u‖ ≤ (Fintype.card κ : ℝ) * (N * (M : ℝ)) := by
  apply le_trans (norm_sum_le _ _)
  calc
    _ ≤ ∑ _j : κ, (N : ℝ) * M := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_zsmul]
      exact mul_le_mul (by exact_mod_cast hc j) (hu j) (norm_nonneg _) (Nat.cast_nonneg _)
    _ = _ := by simp

theorem period_bound (hi : LinearIndependent ℚ (line.mkQ ∘ u))
    (h : x = dot u q + r • Rel.tau) (hs : HasShort (Complex.exp ∘ extra x u) N)
    (hx : ‖x‖ ≤ M) (hu : ∀ j, ‖u j‖ ≤ M) :
    Func.HeightLE q N ∧ r.den ≤ N ∧ r.num.natAbs ≤ (Fintype.card κ + 1) * M * N := by
  obtain ⟨hq,hr,d,c,k,hd,hc,hk,he⟩ := unwrap hi h hs
  refine ⟨hq,hr,hk.trans ?_⟩
  have h₁ : ‖d • x‖ ≤ (N : ℝ) * M := by
    rw [norm_zsmul]
    exact mul_le_mul (by exact_mod_cast hd) hx (norm_nonneg _) (Nat.cast_nonneg _)
  have h₂ : (k.natAbs : ℝ) ≤ (Fintype.card κ + (1 : ℝ)) * M * N := by
    calc
      _ ≤ (k.natAbs : ℝ) * ‖Rel.tau‖ := le_mul_of_one_le_right (by positivity) norm_period
      _ = ‖d • x + Rel.row c u‖ := by rw [he,norm_zsmul]
      _ ≤ ‖d • x‖ + ‖Rel.row c u‖ := norm_add_le _ _
      _ ≤ (N : ℝ) * M + (Fintype.card κ : ℝ) * (N * (M : ℝ)) :=
        add_le_add h₁ (row_bound hc hu)
      _ = _ := by ring
  exact_mod_cast h₂

end SEAC.Pos
