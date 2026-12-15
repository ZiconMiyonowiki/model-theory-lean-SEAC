import SEAC.HeightShort
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Short rows span the full rational relation space

Elimination is by support. A shortened relation has no coefficients
outside the support of the initial row. Eliminating one coordinate
therefore gives a strictly smaller support, even when the shortened row
does not involve every original coordinate.
-/

noncomputable section
namespace SEAC.Height
open Set Polynomial NumberField _root_.Height
open scoped Classical IntermediateField


variable {ι : Type*} [Fintype ι] {d : ℕ} {H : ℝ}

def ratRow (m : ι → ℤ) : ι → ℚ := fun i => (m i : ℚ)

def rowBound (d : ℕ) (H : ℝ) (n : ℕ) :=
  shortFactor d n * (Real.log H + 1) ^ n

def smallRows (d : ℕ) (H : ℝ) (g : ι → ℂ) : Set (ι → ℚ) :=
  {v | ∃ m : ι → ℤ, word g m = 1 ∧
    (∀ i, |(m i : ℝ)| ≤ rowBound d H (Fintype.card ι)) ∧ ratRow m = v}

def torsionRows (g : ι → ℂ) : Set (ι → ℚ) :=
  {v | ∃ m : ι → ℤ, torsionRow g m ∧ ratRow m = v}

omit [Fintype ι] in
theorem ratRow_eliminate {m q : ι → ℤ} (j : ι) :
    ratRow (fun i => q j * m i + (-m j) * q i) =
      (q j : ℚ) • ratRow m + ((-m j : ℤ) : ℚ) • ratRow q := by
  ext i
  simp [ratRow]

theorem torsion_mem_of_support (hH : 1 ≤ H) (g : ι → ℂ)
    (hn : ∀ i, g i ≠ 0) (hg : ∀ i, Equation d H (g i))
    (s : Finset ι) (m : ι → ℤ) (ht : torsionRow g m) (hm : ∀ i, i ∉ s → m i = 0) :
    ratRow m ∈ Submodule.span ℚ (smallRows d H g) := by
  induction s using Finset.strongInductionOn generalizing m with
  | _ s ih =>
    by_cases hm0 : m = 0
    · have hz : ratRow m = 0 := by ext i; simp [ratRow, hm0]
      rw [hz]
      exact Submodule.zero_mem _
    obtain ⟨q,hq,he,hsub,hb⟩ := shorten hH g hn hg m hm0 ht
    let P := Submodule.span ℚ (smallRows d H g)
    have hqP : ratRow q ∈ P := Submodule.subset_span ⟨q,he,hb,rfl⟩
    have hne : ∃ j, q j ≠ 0 := by
      by_contra! h
      exact hq (funext h)
    obtain ⟨j,hj⟩ := hne
    have hj' : j ∈ s := by
      by_contra h
      exact hj (hsub j (hm j h))
    have hrow : ratRow (fun i => q j * m i + (-m j) * q i) ∈ P := by
      apply ih (s.erase j) (Finset.erase_ssubset hj') _ (ht.eliminate hn he j)
      intro i hi
      by_cases hij : i = j
      · subst i
        ring
      · have hz := hm i (fun h => hi (Finset.mem_erase.mpr ⟨hij,h⟩))
        simp only [hz,hsub i hz,mul_zero,add_zero]
    rw [ratRow_eliminate] at hrow
    have hsm := P.sub_mem hrow (P.smul_mem ((-m j : ℤ) : ℚ) hqP)
    rw [add_sub_cancel_right] at hsm
    exact (P.smul_mem_iff (by exact_mod_cast hj : (q j : ℚ) ≠ 0)).mp hsm

theorem torsion_span (hH : 1 ≤ H) (g : ι → ℂ)
    (hn : ∀ i, g i ≠ 0) (hg : ∀ i, Equation d H (g i)) :
    Submodule.span ℚ (torsionRows g) = Submodule.span ℚ (smallRows d H g) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨m,ht,rfl⟩
    exact torsion_mem_of_support hH g hn hg Finset.univ m ht (by simp)
  · apply Submodule.span_mono
    rintro _ ⟨m,he,_,rfl⟩
    exact ⟨m,torsionRow_of_one he,rfl⟩

theorem short_basis (hH : 1 ≤ H) (g : ι → ℂ)
    (hn : ∀ i, g i ≠ 0) (hg : ∀ i, Equation d H (g i)) :
    ∃ b : Set (ι → ℚ), b.Finite ∧ b ⊆ smallRows d H g ∧
      LinearIndependent ℚ ((↑) : b → (ι → ℚ)) ∧
      Submodule.span ℚ b = Submodule.span ℚ (torsionRows g) := by
  obtain ⟨b,hb,hs,hli⟩ := exists_linearIndependent ℚ (smallRows d H g)
  exact ⟨b,hli.setFinite,hb,hli,hs.trans (torsion_span hH g hn hg).symm⟩

theorem projected_short_basis {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
    (f : (ι → ℚ) →ₗ[ℚ] V) (hH : 1 ≤ H) (g : ι → ℂ)
    (hn : ∀ i, g i ≠ 0) (hg : ∀ i, Equation d H (g i)) :
    ∃ b : Set V, b.Finite ∧ b ⊆ f '' smallRows d H g ∧
      LinearIndependent ℚ ((↑) : b → V) ∧
      Submodule.span ℚ b = Submodule.span ℚ (f '' torsionRows g) := by
  obtain ⟨b,hb,hs,hli⟩ := exists_linearIndependent ℚ (f '' smallRows d H g)
  refine ⟨b,hli.setFinite,hb,hli,hs.trans ?_⟩
  rw [← Submodule.map_span, ← Submodule.map_span,torsion_span hH g hn hg]

end SEAC.Height
