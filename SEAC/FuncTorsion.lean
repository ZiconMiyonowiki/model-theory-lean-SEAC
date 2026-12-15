import SEAC.FuncField
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Data.Nat.Factorization.Basic

/-! Uniform order for torsion power products. -/

open Polynomial
noncomputable section
namespace SEAC.Func

lemma dvd_factorial_of_totient {n N : ℕ} (hn : 0 < n) (h : n.totient ≤ N) :
    n ∣ (N * 2).factorial := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hk
  cases k with
  | zero => simp
  | succ k =>
    have hl := (Nat.le_of_dvd (Nat.totient_pos.mpr hn) (Nat.totient_dvd_of_dvd hk)).trans h
    rw [Nat.totient_prime_pow_succ hp] at hl
    apply Nat.dvd_factorial (pow_pos hp.pos _)
    rw [pow_succ]
    calc
      p ^ k * p ≤ p ^ k * ((p-1)*2) :=
        Nat.mul_le_mul_left _ (by have := hp.two_le; omega)
      _ = p ^ k * (p-1) * 2 := (Nat.mul_assoc _ _ _).symm
      _ ≤ N * 2 := Nat.mul_le_mul_right 2 hl

lemma algebraic_of_torsion {x : ℂ} (h : IsOfFinOrder x) : IsAlgebraic ℚ x := by
  obtain ⟨d,hd,he⟩ := h.exists_pow_eq_one
  exact ⟨X ^ d - C 1, (monic_X_pow_sub_C (1 : ℚ) hd.ne').ne_zero, by simp [he]⟩

lemma torsion_bound {x : ℂ} {N : ℕ} (h : IsOfFinOrder x)
    (hd : (minpoly ℚ x).natDegree ≤ N) : x ^ (N * 2).factorial = 1 := by
  rw [← cyclotomic_eq_minpoly_rat (IsPrimitiveRoot.orderOf x) h.orderOf_pos,
    natDegree_cyclotomic] at hd
  exact orderOf_dvd_iff_pow_eq_one.mp (dvd_factorial_of_totient h.orderOf_pos hd)

variable {ι κ : Type} [Fintype ι]

lemma height_exists [Fintype κ] (q : κ → ℚ) : ∃ H, HeightLE q H := by
  let f := fun j => max (q j).num.natAbs (q j).den
  exact ⟨Finset.univ.sup f, fun j =>
    max_le_iff.mp (Finset.le_sup (f := f) (Finset.mem_univ j))⟩

/-- One bound for all algebraic products, including exponents of arbitrary size. -/
theorem uniform_degree [Fintype κ] (P : Family κ) :
    ∃ N : ℕ, ∀ (q : κ → ℚ) (y : ι → ℂ), (∀ i, y i ≠ 0) →
      (∀ i, IsRootIn P q (y i)) → ∀ m, IsAlgebraic ℚ (mon y m) →
        (minpoly ℚ (mon y m)).natDegree ≤ N := by
  obtain ⟨N,hN⟩ := uniform_field (ι := ι) P
  refine ⟨N, fun q y hy he m hm => ?_⟩
  obtain ⟨K,hK,hk,hb⟩ := hN q y hy he (height_exists q)
  exact (degree_le_of_mem ((hb m).mp hm)).2.trans hk

/-- There is one exponent killing every torsion power product,
independent of parameters, specialization and integral row. -/
theorem uniform_torsion [Fintype κ] (P : Family κ) :
    ∃ N : ℕ, 0 < N ∧ ∀ (q : κ → ℚ) (y : ι → ℂ), (∀ i, y i ≠ 0) →
      (∀ i, IsRootIn P q (y i)) →
      ∀ m : ι → ℤ, (∃ d : ℕ, 0 < d ∧ (mon y m) ^ d = 1) → (mon y m) ^ N = 1 := by
  obtain ⟨D,hD⟩ := uniform_degree (ι := ι) P
  refine ⟨(D * 2).factorial, Nat.factorial_pos _, fun q y hy he m hm => ?_⟩
  have ht := isOfFinOrder_iff_pow_eq_one.mpr hm
  exact torsion_bound ht (hD q y hy he m (algebraic_of_torsion ht))

end SEAC.Func
