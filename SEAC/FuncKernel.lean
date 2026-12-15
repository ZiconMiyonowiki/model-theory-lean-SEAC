import SEAC.FuncSlices
import SEAC.FuncRows
import Mathlib.RingTheory.Noetherian.Basic

/-! Finite tables for the full integral module of relations with algebraic product. -/

open Polynomial
noncomputable section
namespace SEAC.Func

variable {ι : Type} [Fintype ι]

lemma mon_mem {K : Subfield ℂ} {y : ι → ℂ} (hy : ∀ i, y i ∈ K)
    (m : ι → ℤ) : mon y m ∈ K := by
  unfold mon
  exact prod_mem fun i _ => K.zpow_mem (hy i) _

/-- Common kernel in the integral lattice. -/
def rowKernel (R : Finset (ι → ℤ)) : Submodule ℤ (ι → ℤ) where
  carrier := {m | ∀ k ∈ R, ∑ i, k i * m i = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy k hk
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hx k hk, hy k hk, add_zero]
  smul_mem' := by
    intro z x hx k hk
    simp only [Pi.smul_apply, smul_eq_mul]
    simp_rw [mul_left_comm (k _) z]
    rw [← Finset.mul_sum, hx k hk, mul_zero]

lemma rowKernel_fg (R : Finset (ι → ℤ)) :
    ∃ B : Finset (ι → ℤ), Submodule.span ℤ (B : Set (ι → ℤ)) = rowKernel R := by
  classical
  exact IsNoetherian.noetherian _

def generators (R : Finset (ι → ℤ)) := Classical.choose (rowKernel_fg R)

def tables (ι : Type) [Fintype ι] (D : ℕ) : Finset (Finset (ι → ℤ)) := by
  classical
  exact (rowBox ι (D * D.factorial)).powerset.image generators

/-- A single finite table family works for every admissible tuple. In particular
one does not need to test finitely many prescribed candidate monomials. -/
theorem tables_of_slices (split : ∀ p : ℂ[X], p.Splits)
    {S : Finset ℂ} {y : ι → ℂ} {D : ℕ}
    (hy : ∀ i, y i ≠ 0) (hbase : ∀ i, y i ∈ ac (Subfield.closure (S : Set ℂ)))
    (he : ∀ a ∈ sliceTests S, ∀ i, SliceEq a.1 a.2 (y i) D) :
    ∃ B ∈ tables ι D, ∀ m, IsAlgebraic ℚ (mon y m) ↔
      m ∈ Submodule.span ℤ (B : Set (ι → ℤ)) := by
  classical
  let R := (rowBox ι (D * D.factorial)).filter
    (fun k => ∀ m, IsAlgebraic ℚ (mon y m) → ∑ i, k i * m i = 0)
  refine ⟨generators R, Finset.mem_image.mpr
    ⟨R, Finset.mem_powerset.mpr (Finset.filter_subset _ _), rfl⟩, fun m => ?_⟩
  rw [show Submodule.span ℤ ((generators R) : Set (ι → ℤ)) = rowKernel R from
    Classical.choose_spec (rowKernel_fg R)]
  refine ⟨fun hm k hk => (Finset.mem_filter.mp hk).2 m hm, fun hm => ?_⟩
  refine (slice_criterion S (mon_mem hbase m)).mpr fun a ha =>
    (valuation_criterion (mon_ne_zero hy m)).mpr fun V hv => ?_
  obtain ⟨k, hk, hk'⟩ := valuation_row split hv hy (he a ha)
  apply (hk' m).mpr
  refine hm k (Finset.mem_filter.mpr ⟨hk, fun z hz => (hk' z).mp ?_⟩)
  exact hv _ (ac_mono (prime_le _) (mem_ac_prime.mpr hz)) (mon_ne_zero hy z)

end SEAC.Func
