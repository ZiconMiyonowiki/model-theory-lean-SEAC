import SEAC.FuncValuation
import Mathlib.Data.Nat.Factorial.Basic

/-! A uniform denominator for the slopes of a one-variable equation. -/

open Polynomial
noncomputable section
namespace SEAC.Func

/-- A nonzero equation in the value with coefficients polynomial in the
slice variable. Both degrees are at most the indicated bound. -/
def SliceEq (K : Subfield ℂ) (t y : ℂ) (D : ℕ) : Prop :=
  ∃ n ≤ D, ∃ p : Fin n → K[X],
    (∀ i, (p i).natDegree ≤ D) ∧ (∃ i, (p i).aeval t ≠ 0) ∧
      ∑ i : Fin n, (p i).aeval t * y ^ i.val = 0

lemma SliceEq.mono {K : Subfield ℂ} {t y : ℂ} {D D' : ℕ}
    (h : SliceEq K t y D) (hD : D ≤ D') : SliceEq K t y D' := by
  obtain ⟨n, hn, p, hp, he, hz⟩ := h
  exact ⟨n, hn.trans hD, p, (fun i => (hp i).trans hD), he, hz⟩

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]

private lemma clear_denominator {x g : Γ} (hx : x ≠ 0) (hg : g ≠ 0)
    {D i j a b : ℕ} (hi : i < j) (hj : j ≤ D) (ha : a ≤ D) (hb : b ≤ D)
    (he : g ^ a * x ^ i = g ^ b * x ^ j) :
    ∃ k : ℤ, k.natAbs ≤ D * D.factorial ∧ x ^ D.factorial = g ^ k := by
  have h1 : x ^ (j - i) = g ^ a / g ^ b := by
    apply (eq_div_iff (pow_ne_zero b hg)).mpr
    apply mul_right_cancel₀ (pow_ne_zero i hx)
    rw [he, mul_right_comm, ← pow_add, Nat.sub_add_cancel hi.le, mul_comm]
  obtain ⟨r, hr⟩ := Nat.dvd_factorial (Nat.sub_pos_of_lt hi) ((Nat.sub_le _ _).trans hj)
  have hr' : r ≤ D.factorial := by
    exact Nat.le_of_dvd (Nat.factorial_pos _) ⟨_, hr.trans (Nat.mul_comm _ _)⟩
  refine ⟨((a : ℤ) - (b : ℤ)) * (r : ℤ), ?_, ?_⟩
  · rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul (by omega) hr'
  · rw [hr, pow_mul, h1, zpow_mul, zpow_natCast, zpow_sub₀ hg, zpow_natCast, zpow_natCast]

lemma slope {K : Subfield ℂ} {t y : ℂ} {D : ℕ} {v : Valuation ℂ Γ} {g : Γ}
    (hg : g ≠ 0) (hv : ∀ p : K[X], p.aeval t ≠ 0 →
      ∃ j ≤ p.natDegree, v (p.aeval t) = g ^ j)
    (hy : y ≠ 0) (he : SliceEq K t y D) :
    ∃ k : ℤ, k.natAbs ≤ D * D.factorial ∧ (v y) ^ D.factorial = g ^ k := by
  obtain ⟨n, hn, p, hp, ⟨l, hl⟩, hz⟩ := he
  let f := fun i : Fin n => (p i).aeval t * y ^ i.val
  have hl' : v (f l) ≠ 0 := (_root_.map_ne_zero v).mpr (mul_ne_zero hl (pow_ne_zero _ hy))
  have hsum : v (∑ i, f i) = 0 := by rw [show ∑ i, f i = 0 from hz, map_zero]
  obtain ⟨i, _, j, _, hij, hi, hj, he⟩ := v.exists_map_eq_of_map_sum_eq_zero
    (Finset.mem_univ l) hl' hsum
  obtain ⟨a, ha, hfa⟩ := hv (p i) (left_ne_zero_of_mul ((_root_.map_ne_zero v).mp hi))
  obtain ⟨b, hb, hfb⟩ := hv (p j) (left_ne_zero_of_mul ((_root_.map_ne_zero v).mp hj))
  dsimp only [f] at he
  rw [map_mul, map_mul, map_pow, map_pow, hfa, hfb] at he
  have hy' : v y ≠ 0 := (_root_.map_ne_zero v).mpr hy
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
  · exact clear_denominator hy' hg hlt (j.isLt.le.trans hn)
      (ha.trans (hp i)) (hb.trans (hp j)) he
  · exact clear_denominator hy' hg hlt (i.isLt.le.trans hn)
      (hb.trans (hp j)) (ha.trans (hp i)) he.symm

end SEAC.Func
