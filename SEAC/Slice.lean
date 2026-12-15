import SEAC.Truncate

/-!
# Simultaneous slicing down to the number of coordinate pairs
-/

noncomputable section
namespace SEAC.Geo
open Cardinal IntermediateField

variable {ι : Type} [Fintype ι] {K : Base ℂ}

theorem cut_steps (x : ι → ℂ) (n k : ℕ) (hk : Algebra.trdeg ℚ K < ℵ₀)
    (hd : td K (Set.range x) = ((n + k : ℕ) : Cardinal)) :
    ∃ L : Base ℂ, K ≤ L ∧ Algebra.trdeg ℚ L < ℵ₀ ∧
      ∀ T : Set ℂ, T ⊆ extend K (Set.range x) →
        td L T = min (td K T) (n : Cardinal) := by
  induction k generalizing K with
  | zero =>
    simp only [Nat.add_zero] at hd
    exact ⟨K,le_rfl,hk,fun _ ht => (min_eq_left ((td_le_of_mem ht).trans hd.le)).symm⟩
  | succ k ih =>
    rw [Nat.add_succ, Nat.cast_succ] at hd
    obtain ⟨B,hle,hb,H⟩ := one_cut x hk hd
    have he := H _ (subset_extend _ _)
    rw [hd, min_eq_right (le_self_add : ((n + k : ℕ) : Cardinal) ≤ ((n + k : ℕ) : Cardinal) + 1)] at he
    obtain ⟨L,hl,hL,J⟩ := ih hb he
    refine ⟨L, hle.trans hl, hL, ?_⟩
    intro T ht
    have ht' : T ⊆ extend B (Set.range x) := fun _ hc =>
      extend_mono hle (Set.Subset.refl _) (ht hc)
    rw [J _ ht',H _ ht,min_assoc, min_eq_right (show (n : Cardinal) ≤ ((n+k : ℕ) : Cardinal)
      by exact_mod_cast Nat.le_add_right n k)]

/-- This applies even to the entire family of integral projections, without
an enumeration and without an intersection of open sets. -/
theorem cut_to (x : ι → ℂ) (n : ℕ) (hk : Algebra.trdeg ℚ K < ℵ₀)
    (hd : (n : Cardinal) ≤ td K (Set.range x)) :
    ∃ L : Base ℂ, K ≤ L ∧ Algebra.trdeg ℚ L < ℵ₀ ∧
      ∀ T : Set ℂ, T ⊆ extend K (Set.range x) →
        td L T = min (td K T) (n : Cardinal) := by
  obtain ⟨d,he⟩ := Cardinal.lt_aleph0.mp (td_finite K (Set.finite_range x))
  rw [he] at hd
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show n ≤ d by exact_mod_cast hd)
  exact cut_steps x n k hk he

end SEAC.Geo
