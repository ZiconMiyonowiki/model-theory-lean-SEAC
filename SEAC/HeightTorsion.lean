import SEAC.HeightEquation
import SEAC.HeightNorthcott

/-!
# A common exponent for all torsion monomials
-/

noncomputable section
namespace SEAC.Height
open Set Polynomial NumberField _root_.Height
open scoped Classical IntermediateField


variable {ι : Type*} [Fintype ι] {d : ℕ} {H : ℝ}

theorem monomial_torsion (g : ι → ℂ) (r : ι → ℤ)
    (hg : ∀ i, IsAlgebraic ℚ (g i)) (hd : ∀ i, (minpoly ℚ (g i)).natDegree ≤ d)
    (ht : ∃ n : ℕ, 0 < n ∧ (∏ i, g i ^ r i)^n = 1) :
    (∏ i, g i ^ r i) ^ rootExponent (d ^ Fintype.card ι) = 1 := by
  obtain ⟨ha,hb⟩ := monomial_degree g r hg hd
  obtain ⟨n,hn,he⟩ := ht
  exact bounded_torsion_exponent ha hb hn he

theorem equation_monomial_torsion (g : ι → ℂ) (r : ι → ℤ)
    (hg : ∀ i, Equation d H (g i))
    (ht : ∃ n : ℕ, 0 < n ∧ (∏ i, g i ^ r i)^n = 1) :
    (∏ i, g i ^ r i) ^ rootExponent (d ^ Fintype.card ι) = 1 :=
  monomial_torsion g r (fun i => (hg i).degree.1) (fun i => (hg i).degree.2) ht

theorem equation_monomial_gap {q : ι → ℤ}
    (hH : 1 ≤ H) (g : ι → ℂ) (r : ι → ℤ) (ζ : ℂ) (m : ℕ)
    (hn : ∀ i, g i ≠ 0) (hg : ∀ i, Equation d H (g i))
    (hz : ∃ n : ℕ, 0 < n ∧ ζ ^ n = 1) (hm : 0 < m)
    (he : (∏ i, g i ^ q i)^m = ζ * ∏ i, g i ^ r i)
    (hs : (Real.log H + 1) * ((∑ i, (r i).natAbs : ℕ) : ℝ) <
      equationGap (d ^ Fintype.card ι) d * m) :
    (∏ i, g i ^ q i) ^ rootExponent (d ^ Fintype.card ι) = 1 := by
  obtain ⟨ha,hb⟩ := equation_monomial_degree g q hg
  have hn' : (∏ i, g i ^ q i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hn i)
  exact gap_equation_exact hH g r _ ζ m hn hg hn' ha hb hz hm he hs

end SEAC.Height
