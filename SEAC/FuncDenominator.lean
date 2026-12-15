import SEAC.FuncTorsion
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.Rat.Lemmas

/-! Uniform control of the denominator of the periodic part of an affine position. -/

open Polynomial
noncomputable section
namespace SEAC.Func

lemma exp_rat_period (r : ℚ) (M : ℕ) :
    Complex.exp ((M : ℂ) * (r : ℂ) * (2 * Real.pi * Complex.I)) = 1 ↔ r.den ∣ M := by
  rw [Complex.exp_eq_one_iff]
  have hτ : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  constructor
  · rintro ⟨a,ha⟩
    by_cases h : M = 0
    · rw [h]; exact dvd_zero _
    have he : (M : ℂ) * (r : ℂ) = a := mul_right_cancel₀ hτ ha
    have he' : (M : ℚ) * r = (a : ℚ) := by exact_mod_cast he
    have hr : r = Rat.divInt a M := by
      rw [Rat.divInt_eq_div, Int.cast_natCast, eq_div_iff (Nat.cast_ne_zero.mpr h), mul_comm]
      exact he'
    rw [hr]
    exact Int.natCast_dvd_natCast.mp (Rat.den_dvd _ _)
  · rintro ⟨k,hk⟩
    refine ⟨k * r.num, ?_⟩
    have h : (r.den : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
    rw [hk, Nat.cast_mul, Rat.cast_def, Int.cast_mul, Int.cast_natCast]
    congr 1
    rw [mul_comm (r.den : ℂ), mul_assoc, mul_div_cancel₀ _ h]

/-- Applied after clearing the nonperiodic rational coefficients of a
position, this controls its residual rational period coefficient. -/
theorem uniform_denominator {ι κ : Type} [Fintype ι] [Fintype κ] (P : Family κ) :
    ∃ N : ℕ, 0 < N ∧ ∀ (q : κ → ℚ) (y : ι → ℂ), (∀ i, y i ≠ 0) →
      (∀ i, IsRootIn P q (y i)) →
      ∀ (m : ι → ℤ) (D : ℕ) (r : ℚ),
        mon y m = Complex.exp ((D : ℂ) * (r : ℂ) * (2 * Real.pi * Complex.I)) →
          r.den ∣ N * D := by
  obtain ⟨N,hN,ht⟩ := uniform_torsion (ι := ι) P
  refine ⟨N,hN,fun q y hy he m D r hm => ?_⟩
  have hp (k : ℕ) : mon y m ^ k = 1 ↔ r.den ∣ k * D := by
    rw [hm, ← Complex.exp_nat_mul, ← exp_rat_period, Nat.cast_mul]
    simp only [mul_assoc]
  apply (hp N).mp
  exact ht q y hy he m ⟨r.den, r.den_pos, (hp r.den).mpr (dvd_mul_right _ _)⟩

end SEAC.Func
