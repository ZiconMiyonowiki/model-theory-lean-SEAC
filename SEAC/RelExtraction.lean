import SEAC.RelRows
import Mathlib.RingTheory.Localization.Finiteness

/-!
# Extracting a rational basis and clearing the denominators

This makes the Laurent monomial appearing in an integral power of each
dependent exponential explicit. The collection of generators may be empty.
-/

noncomputable section
namespace SEAC.Rel
open Set Module Cardinal
open scoped Classical

theorem integral_row {ι : Type} [Fintype ι] (z : ι → ℂ) {x : ℂ}
    (hx : x ∈ Submodule.span ℚ (range z)) :
    ∃ d : ℕ, 0 < d ∧ ∃ m : ι → ℤ, (d : ℤ) • x = row m z := by
  obtain ⟨n,hn⟩ := multiple_mem_span_of_mem_localization_span (nonZeroDivisors ℤ) ℚ _ _ hx
  refine ⟨n.val.natAbs, Int.natAbs_pos.mpr (nonZeroDivisors.coe_ne_zero n), ?_⟩
  have hp : (n.val.natAbs : ℤ) • x ∈ Submodule.span ℤ (range z) := by
    rw [Int.natCast_natAbs]
    rcases abs_choice n.val with h|h
    · rw [h]
      exact hn
    · rw [h,neg_smul]
      exact (Submodule.span ℤ (range z)).neg_mem hn
  obtain ⟨m,hm⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hp
  exact ⟨m,hm.symm⟩

theorem exp_laurent {ι : Type} [Fintype ι] (z : ι → ℂ) {x : ℂ}
    (hx : x ∈ Submodule.span ℚ (range z)) :
    ∃ d : ℕ, 0 < d ∧ ∃ m : ι → ℤ, Complex.exp x ^ d = character m (Complex.exp ∘ z) := by
  obtain ⟨d,hd,m,hm⟩ := integral_row z hx
  refine ⟨d,hd,m,?_⟩
  rw [← exp_row, ← hm, zsmul_eq_mul, Int.cast_natCast, Complex.exp_nat_mul]

theorem extract_basis {S : Set ℂ} (hS : S.Finite) :
    ∃ T ⊆ S, T.Finite ∧ LinearIndependent ℚ (Subtype.val : T → ℂ) ∧
      Submodule.span ℚ T = Submodule.span ℚ S ∧
      closed (generated T) = closed (generated S) ∧
      Algebra.trdeg ℚ (generated T) = Algebra.trdeg ℚ (generated S) := by
  obtain ⟨T,hT,he,hi⟩ := exists_linearIndependent ℚ S
  refine ⟨T,hT,hS.subset hT,hi,he,?_,?_⟩
  · rw [← K_span, ← K_span, he]
  · rw [← trdeg_span, ← trdeg_span, he]

theorem trdeg_empty : Algebra.trdeg ℚ (generated ∅) = 0 := by
  have h : generated ∅ = ⊥ := by simp [generated]
  rw [h]
  exact trdeg_eq_zero (R := ℚ)

end SEAC.Rel
