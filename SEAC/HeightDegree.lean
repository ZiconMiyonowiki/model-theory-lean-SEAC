import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.FieldTheory.Minpoly.Finite

/-!
# A single field for all integer monomials

The degree estimate includes the empty family and holds for every
integer exponent vector at once.
-/

noncomputable section
namespace SEAC.Height
open IntermediateField
open scoped Classical IntermediateField

variable {ι : Type*} {D : ℕ}

theorem finrank_compositum_le (g : ι → ℂ)
    (hg : ∀ i, IsAlgebraic ℚ (g i))
    (hd : ∀ i, (minpoly ℚ (g i)).natDegree ≤ D) (s : Finset ι) :
    Module.finrank ℚ (adjoin ℚ (g '' (s : Set ι))) ≤ D ^ s.card := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty,Set.image_empty,adjoin_empty,IntermediateField.finrank_bot,
      Finset.card_empty,pow_zero]
  | @insert i s hmem ih =>
    rw [Finset.coe_insert,Set.image_insert_eq,← Set.singleton_union,adjoin_union,
      Finset.card_insert_of_notMem hmem,pow_succ']
    refine (finrank_sup_le _ _).trans (Nat.mul_le_mul ?_ ih)
    exact (adjoin.finrank (hg i).isIntegral).le.trans (hd i)

theorem degree_of_mem {F : IntermediateField ℚ ℂ} [FiniteDimensional ℚ F]
    {x : ℂ} (hx : x ∈ F) :
    IsAlgebraic ℚ x ∧ (minpoly ℚ x).natDegree ≤ Module.finrank ℚ F := by
  let a : F := ⟨x,hx⟩
  have ha := Algebra.IsAlgebraic.isAlgebraic (R := ℚ) a
  change IsAlgebraic ℚ (F.val a) ∧ (minpoly ℚ (F.val a)).natDegree ≤ _
  rw [minpoly.algHom_eq F.val F.val.injective]
  exact ⟨ha.algHom F.val, minpoly.natDegree_le a⟩

variable [Fintype ι]

theorem field_degree (g : ι → ℂ) (hg : ∀ i, IsAlgebraic ℚ (g i))
    (hd : ∀ i, (minpoly ℚ (g i)).natDegree ≤ D) :
    FiniteDimensional ℚ (adjoin ℚ (Set.range g)) ∧
      Module.finrank ℚ (adjoin ℚ (Set.range g)) ≤ D ^ Fintype.card ι := by
  constructor
  · have : Finite (Set.range g) := (Set.finite_range g).to_subtype
    apply finiteDimensional_adjoin
    rintro _ ⟨i, rfl⟩
    exact (hg i).isIntegral
  · have he := finrank_compositum_le g hg hd Finset.univ
    rwa [Finset.coe_univ, Set.image_univ, Finset.card_univ] at he

theorem monomial_degree (g : ι → ℂ) (r : ι → ℤ)
    (hg : ∀ i, IsAlgebraic ℚ (g i)) (hd : ∀ i, (minpoly ℚ (g i)).natDegree ≤ D) :
    IsAlgebraic ℚ (∏ i, g i ^ r i) ∧
      (minpoly ℚ (∏ i, g i ^ r i)).natDegree ≤ D ^ Fintype.card ι := by
  obtain ⟨hfd,hle⟩ := field_degree g hg hd
  have hmem : (∏ i, g i ^ r i) ∈ adjoin ℚ (Set.range g) := by
    exact prod_mem fun i _ => zpow_mem (subset_adjoin ℚ (Set.range g) ⟨i,rfl⟩) _
  obtain ⟨ha,hb⟩ := degree_of_mem hmem
  exact ⟨ha,hb.trans hle⟩

end SEAC.Height
