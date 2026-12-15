import SEAC.HeightControlled

/-!
# Integer powers and products with a root of unity
-/

noncomputable section
namespace SEAC.Height
open scoped Classical

variable {H : ℝ} {x : ℂ}

theorem Controlled.pow (h : Controlled H x) (n : ℕ) : Controlled (H^n) (x^n) := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero]
    exact controlled_one
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact ih.mul h

theorem controlled_zpow (hx : Controlled H x) (hi : Controlled H x⁻¹) (r : ℤ) :
    Controlled (H ^ r.natAbs) (x ^ r) := by
  cases r with
  | ofNat n =>
    change Controlled (H ^ n) (x ^ (n : ℤ))
    rw [zpow_natCast]
    exact hx.pow _
  | negSucc n =>
    change Controlled (H ^ (n+1)) (x ^ Int.negSucc n)
    rw [Int.negSucc_eq, zpow_neg, ← Nat.cast_succ, zpow_natCast, ← inv_pow]
    exact hi.pow _

variable {ι : Type*}

theorem controlled_prod_finset (g : ι → ℂ) (r : ι → ℤ)
    (hg : ∀ i, Controlled H (g i)) (hi : ∀ i, Controlled H (g i)⁻¹) (s : Finset ι) :
    Controlled (H ^ (∑ i ∈ s, (r i).natAbs)) (∏ i ∈ s, g i ^ r i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, pow_zero, Finset.prod_empty]
    exact controlled_one
  | @insert i s hmem ih =>
    rw [Finset.sum_insert hmem, pow_add, Finset.prod_insert hmem]
    exact (controlled_zpow (hg i) (hi i) _).mul ih

variable [Fintype ι]

theorem controlled_prod (g : ι → ℂ) (r : ι → ℤ)
    (hg : ∀ i, Controlled H (g i)) (hi : ∀ i, Controlled H (g i)⁻¹) :
    Controlled (H ^ (∑ i, (r i).natAbs)) (∏ i, g i ^ r i) :=
  controlled_prod_finset g r hg hi _

theorem controlled_relation (g : ι → ℂ) (r : ι → ℤ)
    (hg : ∀ i, Controlled H (g i)) (hi : ∀ i, Controlled H (g i)⁻¹)
    {w ζ : ℂ} {m : ℕ} (hz : ∃ n : ℕ, 0 < n ∧ ζ ^ n = 1)
    (he : w ^ m = ζ * ∏ i, g i ^ r i) :
    Controlled (H ^ (∑ i, (r i).natAbs)) (w ^ m) := by
  obtain ⟨n, hn, hζ⟩ := hz
  rw [he]
  simpa only [one_mul] using
    (controlled_torsion hn hζ).mul (controlled_prod g r hg hi)

end SEAC.Height
