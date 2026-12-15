import SEAC.FuncSlopes
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval

/-! Each valuation yields a bounded integral linear equation on the entire
lattice. No bound on the tested exponents is required. -/

open Polynomial
noncomputable section
namespace SEAC.Func

variable {ι : Type} [Fintype ι]

def mon (y : ι → ℂ) (m : ι → ℤ) : ℂ := ∏ i, y i ^ m i

lemma mon_ne_zero {y : ι → ℂ} (hy : ∀ i, y i ≠ 0) (m : ι → ℤ) : mon y m ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun i _ => zpow_ne_zero _ (hy i))

def rowBox (ι : Type) [Fintype ι] (N : ℕ) : Finset (ι → ℤ) := by
  classical
  exact Fintype.piFinset (fun _ => Finset.Icc (-(N : ℤ)) N)

lemma mem_rowBox {N : ℕ} {k : ι → ℤ} : k ∈ rowBox ι N ↔ ∀ i, (k i).natAbs ≤ N := by
  classical
  simp only [rowBox, Fintype.mem_piFinset, Finset.mem_Icc]
  exact forall_congr' (fun i => by omega)

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]

omit [Fintype ι] in
private lemma zpow_finsum {g : Γ} (hg : g ≠ 0) (k : ι → ℤ) (s : Finset ι) :
    (∏ i ∈ s, g ^ k i) = g ^ (∑ i ∈ s, k i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, zpow_add₀ hg, ih]

private lemma scaled {v : Valuation ℂ Γ} {g : Γ} {y : ι → ℂ} {N : ℕ} {k : ι → ℤ}
    (hg : g ≠ 0) (hv : ∀ i, v (y i) ^ N = g ^ k i) (m : ι → ℤ) :
    v (mon y m) ^ N = g ^ (∑ i, k i * m i) := by
  rw [mon, map_prod, ← Finset.prod_pow, ← zpow_finsum hg (fun i => k i * m i)]
  apply Finset.prod_congr rfl
  intro i _
  rw [map_zpow₀, ← zpow_natCast, zpow_comm, zpow_natCast, hv, zpow_mul]

lemma valuation_row (split : ∀ p : ℂ[X], p.Splits) {v : Valuation ℂ Γ}
    {K : Subfield ℂ} {t : ℂ} {y : ι → ℂ} {D : ℕ}
    (hv : Trivial v K) (hy : ∀ i, y i ≠ 0) (he : ∀ i, SliceEq K t (y i) D) :
    ∃ k ∈ rowBox ι (D * D.factorial), ∀ m : ι → ℤ,
      v (mon y m) = 1 ↔ ∑ i, k i * m i = 0 := by
  obtain ⟨g, hg, hc⟩ := common_powers split hv t
  choose k hk hh using fun i => slope hg hc (hy i) (he i)
  have ee (m : ι → ℤ) : v (mon y m) = 1 ↔ g ^ (∑ i, k i * m i) = 1 := by
    rw [← scaled hg hh, pow_eq_one_iff_of_nonneg zero_le (Nat.factorial_pos _).ne']
  by_cases h : g = 1
  · refine ⟨0, mem_rowBox.mpr (fun _ => by simp), fun m => ?_⟩
    rw [ee, h]
    simp
  exact ⟨k, mem_rowBox.mpr hk, fun m => (ee m).trans (zpow_eq_one_iff_right₀ zero_le h)⟩

end SEAC.Func
