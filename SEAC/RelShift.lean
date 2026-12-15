import SEAC.RelBase

/-!
# Nonzero multiplicative constants in the base field
-/

noncomputable section
namespace SEAC.Rel
open Set Module Cardinal
open scoped Classical

variable {ι : Type} {F : IntermediateField ℚ ℂ} {A : Submodule ℚ ℂ} {S : Set ℂ}

/-- Changing the multiplicative coordinates by units from the base
leaves the actual coordinate field unchanged. -/
theorem adjoin_shift (z y a : ι → ℂ) (ha : ∀ i, a i ∈ F) (hne : ∀ i, a i ≠ 0) :
    IntermediateField.adjoin F (range z ∪ range (fun i => a i * y i)) =
      IntermediateField.adjoin F (range z ∪ range y) := by
  apply le_antisymm
  · refine IntermediateField.adjoin_le_iff.mpr (union_subset ?_ ?_)
    · exact fun x hx => IntermediateField.subset_adjoin _ _ (Or.inl hx)
    · rintro _ ⟨i,rfl⟩
      exact mul_mem (IntermediateField.adjoin.algebraMap_mem F _ ⟨a i,ha i⟩)
        (IntermediateField.subset_adjoin _ _ (Or.inr (mem_range_self i)))
  · refine IntermediateField.adjoin_le_iff.mpr (union_subset ?_ ?_)
    · exact fun x hx => IntermediateField.subset_adjoin _ _ (Or.inl hx)
    · rintro _ ⟨i,rfl⟩
      have hm : a i * y i ∈ IntermediateField.adjoin F
          (range z ∪ range (fun j => a j * y j)) :=
        IntermediateField.subset_adjoin _ _ (Or.inr (mem_range_self i))
      rw [← mul_div_cancel_left₀ (y i) (hne i)]
      exact div_mem hm (IntermediateField.adjoin.algebraMap_mem F _ ⟨a i,ha i⟩)

theorem Base.rank_shift (b : Base A S) (hF : F ≤ K A) [Finite ι] (z a : ι → ℂ)
    (ha : ∀ i, a i ∈ F) (hne : ∀ i, a i ≠ 0) :
    (finrank ℚ (Submodule.span ℚ (range (A.mkQ ∘ z))) : Cardinal) ≤ Algebra.trdeg F
      (IntermediateField.adjoin F (range z ∪ range (fun i => a i * Complex.exp (z i)))) := by
  rw [adjoin_shift z (fun i => Complex.exp (z i)) a ha hne]
  exact b.rank_over hF z

theorem Base.full_shift (b : Base A S) (hF : F ≤ K A) [Fintype ι] (z a : ι → ℂ)
    (ha : ∀ i, a i ∈ F) (hne : ∀ i, a i ≠ 0)
    (hz : LinearIndependent ℚ (A.mkQ ∘ z)) :
    (Fintype.card ι : Cardinal) ≤ Algebra.trdeg F
      (IntermediateField.adjoin F (range z ∪ range (fun i => a i * Complex.exp (z i)))) := by
  rw [← finrank_span_eq_card hz]
  exact b.rank_shift hF z a ha hne

end SEAC.Rel
