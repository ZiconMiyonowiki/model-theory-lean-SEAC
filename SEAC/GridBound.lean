import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The arithmetic gap for small perturbations of a lattice

For a fixed integral polynomial we control both its size and the effect
of a perturbation. If an integral value is smaller than one in absolute
value, the original point lies on the hypersurface.
-/

noncomputable section
namespace SEAC.Grid
open MvPolynomial

variable {ι : Type}

theorem growth (P : MvPolynomial ι ℤ) :
    ∃ (B : ℝ) (d : ℕ), 0 ≤ B ∧ ∀ R ε : ℝ, 1 ≤ R → 0 ≤ ε →
      ∀ x z : ι → ℂ, (∀ i, ‖x i‖ ≤ R) → (∀ i, ‖z i‖ ≤ R) →
      (∀ i, ‖x i - z i‖ ≤ ε) →
      ‖aeval x P‖ ≤ B * R^d ∧ ‖aeval x P - aeval z P‖ ≤ B * R^d * ε := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨‖(a : ℂ)‖,0,norm_nonneg _,?_⟩
    intro R ε _ he x z _ _ _
    rw [aeval_C,aeval_C,sub_self,norm_zero,pow_zero,mul_one]
    exact ⟨le_rfl,by positivity⟩
  | add P Q hp hq =>
    obtain ⟨B,d,hb,hp⟩ := hp
    obtain ⟨C,e,hc,hq⟩ := hq
    refine ⟨B+C,max d e,add_nonneg hb hc,?_⟩
    intro R ε hr he x z hx hz h
    have hR : 0 < R := lt_of_lt_of_le zero_lt_one hr
    obtain ⟨h₁,h₂⟩ := hp R ε hr he x z hx hz h
    obtain ⟨h₃,h₄⟩ := hq R ε hr he x z hx hz h
    have hu : B * R^d + C * R^e ≤ (B+C) * R^max d e := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (le_max_left ..)) hb)
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (le_max_right ..)) hc)
    rw [map_add,map_add,add_sub_add_comm]
    refine ⟨(norm_add_le _ _).trans ((add_le_add h₁ h₃).trans hu),?_⟩
    apply (norm_add_le _ _).trans ((add_le_add h₂ h₄).trans ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right hu he
  | mul_X P i hp =>
    obtain ⟨B,d,hb,hp⟩ := hp
    refine ⟨B+B,d+1,add_nonneg hb hb,?_⟩
    intro R ε hr he x z hx hz h
    have hR : 0 < R := lt_of_lt_of_le zero_lt_one hr
    obtain ⟨h₁,h₂⟩ := hp R ε hr he x z hx hz h
    rw [map_mul,map_mul,aeval_X,aeval_X,pow_succ]
    have hB : B * R^d ≤ B * R^d * R := le_mul_of_one_le_right (by positivity) hr
    constructor
    · rw [norm_mul,← mul_assoc]
      exact mul_le_mul (h₁.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hb)
        (by positivity))) (hx i) (norm_nonneg _) (by positivity)
    · rw [show aeval x P * x i - aeval z P * z i =
        aeval x P * (x i - z i) + (aeval x P - aeval z P) * z i by ring]
      apply (norm_add_le _ _).trans
      rw [norm_mul,norm_mul]
      calc
        _ ≤ B * R^d * R * ε + B * R^d * ε * R := by
          gcongr
          · exact h₁.trans hB
          · exact h i
          · exact hz i
        _ = _ := by ring

theorem integer_zero {x : ι → ℤ} {P : MvPolynomial ι ℤ}
    (h : ‖aeval (fun i => (x i : ℂ)) P‖ < 1) : aeval (fun i => (x i : ℂ)) P = 0 := by
  have he : aeval (fun i => (x i : ℂ)) P = ((eval x P : ℤ) : ℂ) := by
    exact (eval₂_comp (algebraMap ℤ ℂ) x P).symm
  rw [he] at h ⊢
  rw [Complex.norm_intCast] at h
  by_contra hn
  have hn' : eval x P ≠ 0 := by exact_mod_cast hn
  exact h.not_ge (by exact_mod_cast Int.one_le_abs hn')

theorem transfer (P : MvPolynomial ι ℤ) :
    ∃ (B : ℝ) (d : ℕ), 0 ≤ B ∧ ∀ R ε : ℝ, 1 ≤ R → 0 ≤ ε → B * R^d * ε < 1 →
      ∀ (x : ι → ℤ) (z : ι → ℂ), (∀ i, ‖(x i : ℂ)‖ ≤ R) → (∀ i, ‖z i‖ ≤ R) →
      (∀ i, ‖(x i : ℂ) - z i‖ ≤ ε) → aeval z P = 0 →
      aeval (fun i => (x i : ℂ)) P = 0 := by
  obtain ⟨B,d,hb,h⟩ := growth P
  refine ⟨B,d,hb,?_⟩
  intro R ε hr he ht x z hx hz hd hp
  have hl := (h R ε hr he _ z hx hz hd).2
  rw [hp,sub_zero] at hl
  exact integer_zero (hl.trans_lt ht)

end SEAC.Grid
