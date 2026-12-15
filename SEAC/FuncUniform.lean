import SEAC.FuncSequence

/-! Simultaneous uniformity over all rational parameters. -/

open Polynomial
noncomputable section
namespace SEAC.Func

open Filter

variable {ι κ : Type} [Fintype ι]

def Hits (T : Finset (Finset (ι → ℤ))) (H D : ℕ) (y : ι → ℂ) : Prop :=
  ∃ B ∈ T,
    (∀ m, IsAlgebraic ℚ (mon y m) ↔ m ∈ Submodule.span ℤ (B : Set (ι → ℤ))) ∧
      ∀ b ∈ B, Controlled H D (mon y b)

/-- Compactness of a single sequence gives global uniformity. -/
theorem uniform_with (split : ∀ p : ℂ[X], p.Splits) (P : Family κ) :
    ∃ T : Finset (Finset (ι → ℤ)), ∃ D : ℕ, ∀ H : ℕ, ∀ q : κ → ℚ, ∀ y : ι → ℂ,
      HeightLE q H → (∀ i, y i ≠ 0) → (∀ i, IsRootIn P q (y i)) → Hits T H D y := by
  classical
  let T := fun n => (Finset.range (n+1)).biUnion (tables ι)
  by_contra h
  have bad (d : ℕ) : ∃ H : ℕ, ∃ q : κ → ℚ, ∃ y : ι → ℂ, HeightLE q H ∧
      (∀ i, y i ≠ 0) ∧ (∀ i, IsRootIn P q (y i)) ∧ ¬ Hits (T d) H d y := by
    by_contra! he
    exact h ⟨T d, d, he⟩
  choose H q y hq hnz hy hbad using bad
  obtain ⟨D,B,hB,E,he⟩ := lift_uniform split P hq hnz hy
  have hl : ∀ᶠ n in hyperfilter ℕ, max D E ≤ n :=
    (eventually_ge_atTop (max D E)).filter_mono Nat.hyperfilter_le_atTop
  obtain ⟨n, ⟨hn,hb⟩, hh⟩ := (he.and hl).exists
  have hmem : B ∈ T n := Finset.mem_biUnion.mpr
    ⟨D, Finset.mem_range.mpr (Nat.lt_succ_of_le ((le_max_left _ _).trans hh)), hB⟩
  exact hbad n ⟨B,hmem,hn,fun b h' => (hb b h').mono ((le_max_right _ _).trans hh)⟩

end SEAC.Func
