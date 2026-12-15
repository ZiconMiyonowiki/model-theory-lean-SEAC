import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Projection
import Mathlib.Analysis.Normed.Group.Constructions

/-!
# Published inputs on a single polynomial-exponential equation

Explicit propositions, used only as arguments. The source for all three
statements is A. Günaydın, *Rational solutions of polynomial-exponential
equations*, arXiv:1110.6405, pp. 1–2, https://arxiv.org/pdf/1110.6405.
Finite index types replace numbered coordinates and summands. The norm
on an integer vector is the maximum of the absolute values of its entries.
-/

noncomputable section
namespace SEAC.FiniteRank

open MvPolynomial

variable {s t : Type} [Fintype s] [Fintype t]

/-- Vanishing, with no proper nonempty vanishing subsum. -/
def Nondeg (f : s → ℂ) : Prop :=
  ∑ i, f i = 0 ∧ ∀ S : Finset s, S.Nonempty → S ≠ Finset.univ → ∑ i ∈ S, f i ≠ 0

def phase (α : t → ℂ) (q : t → ℚ) : ℂ := ∑ j, (q j : ℂ) * α j

def character (β : t → ℂ) (n : t → ℤ) : ℂ := ∏ j, β j ^ n j

def periods (β : s → t → ℂ) (n : t → ℤ) : Prop :=
  ∀ i k, character (β i) n = character (β k) n

def common (α : s → t → ℂ) : Submodule ℚ (t → ℚ) where
  carrier := {q | ∀ i k, phase (α i) q = phase (α k) q}
  zero_mem' := by simp [phase]
  add_mem' := by
    intro q r hq hr i k
    have he (a : t → ℂ) : phase a (q+r) = phase a q + phase a r := by
      simp [phase,add_mul,Finset.sum_add_distrib]
    rw [he,he,hq i k,hr i k]
  smul_mem' := by
    intro c q hq i k
    have he (a : t → ℂ) : phase a (c • q) = c * phase a q := by
      simp [phase,Finset.mul_sum,mul_assoc]
    rw [he,he,hq i k]

/-- Theorem 1.1. The rational complement is fixed before choosing N.
Equality in the kernel is equality of the linear phases themselves. -/
def Gunaydin : Prop :=
  ∀ {s t : Type} [Fintype s] [Fintype t] [Nonempty s] [Nonempty t]
    (P : s → MvPolynomial t ℂ) (α : s → t → ℂ)
    (W : Submodule ℚ (t → ℚ)) (hW : IsCompl (common α) W),
    ∃ N : ℕ, 0 < N ∧ ∀ q : t → ℚ,
      Nondeg (fun i => eval (fun j => (q j : ℂ)) (P i) * Complex.exp (phase (α i) q)) →
      ∀ j, ∃ m : ℤ, (N : ℚ) * W.projection (common α) hW.symm q j = m

/-- Theorem 1.2(i), attributed there to Laurent. -/
def LaurentI : Prop :=
  ∀ {s t : Type} [Fintype s] [Fintype t] [Nonempty s] [Nonempty t]
    (c : s → ℂ) (β : s → t → ℂ), (∀ i j, β i j ≠ 0) →
    ∃ F : Finset (t → ℤ), ∀ n : t → ℤ,
      Nondeg (fun i => c i * character (β i) n) ↔ ∃ m ∈ F, periods β (n - m)

/-- Theorem 1.2(ii), attributed there to Laurent. We use only nonzero
integer vectors, so the logarithm always has positive argument. -/
def LaurentII : Prop :=
  ∀ {s t : Type} [Fintype s] [Fintype t] [Nonempty s] [Nonempty t]
    (P : s → MvPolynomial t ℂ) (β : s → t → ℂ), (∀ i j, β i j ≠ 0) →
    ∃ a b : ℝ, ∀ n : t → ℤ, n ≠ 0 →
      Nondeg (fun i => eval (fun j => (n j : ℂ)) (P i) * character (β i) n) →
      ∃ m : t → ℤ, periods β m ∧ ‖n - m‖ < a * Real.log ‖n‖ + b

end SEAC.FiniteRank
