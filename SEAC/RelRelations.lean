import SEAC.RelRows

/-!
# The space of rational rows giving a value in the chosen base
-/

noncomputable section
namespace SEAC.Rel
open Set Module Cardinal
open scoped Classical

variable {ι : Type} [Fintype ι] {A : Submodule ℚ ℂ} {S : Set ℂ}
  {F : IntermediateField ℚ ℂ}

/-- Rational relations modulo A. -/
def relations (A : Submodule ℚ ℂ) (z : ι → ℂ) : Submodule ℚ (ι → ℚ) :=
  LinearMap.ker (Fintype.linearCombination ℚ (A.mkQ ∘ z))

theorem mem_relations (A : Submodule ℚ ℂ) (z : ι → ℂ) (m : ι → ℚ) :
    m ∈ relations A z ↔ (∑ i, m i • z i) ∈ A := by
  rw [relations, LinearMap.mem_ker, Fintype.linearCombination_apply]
  have he : A.mkQ (∑ i, m i • z i) = ∑ i, m i • (A.mkQ ∘ z) i := by
    simp only [map_sum, map_smul, Function.comp_apply]
  rw [← he, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]

theorem relations_eq_bot (A : Submodule ℚ ℂ) (z : ι → ℂ) :
    relations A z = ⊥ ↔ LinearIndependent ℚ (A.mkQ ∘ z) := by
  rw [relations, LinearMap.ker_eq_bot, linearIndependent_iff_injective_fintypeLinearCombination]

theorem relations_eq_top (A : Submodule ℚ ℂ) (z : ι → ℂ) :
    relations A z = ⊤ ↔ ∀ i, z i ∈ A := by
  constructor
  · intro h i
    have hi : Pi.single i 1 ∈ relations A z := h.symm ▸ Submodule.mem_top
    have hm := (mem_relations A z (Pi.single i 1)).mp hi
    simpa [Pi.single_apply, ite_smul] using hm
  · intro h
    apply top_unique
    intro m _
    exact (mem_relations A z m).mpr (A.sum_mem fun i _ => A.smul_mem _ (h i))

theorem rank_sub_relations (A : Submodule ℚ ℂ) (z : ι → ℂ) :
    finrank ℚ (Submodule.span ℚ (range (A.mkQ ∘ z))) =
      Fintype.card ι - finrank ℚ (relations A z) := by
  have h := (Fintype.linearCombination ℚ (A.mkQ ∘ z)).finrank_range_add_finrank_ker
  rw [Fintype.range_linearCombination, finrank_pi] at h
  unfold relations
  omega

theorem Base.rank_defect (b : Base A S) (hF : F ≤ K A) (z a : ι → ℂ)
    (ha : ∀ i, a i ∈ F) (hne : ∀ i, a i ≠ 0) :
    ((Fintype.card ι - finrank ℚ (relations A z) : ℕ) : Cardinal) ≤ Algebra.trdeg F
      (IntermediateField.adjoin F (range z ∪ range (fun i => a i * Complex.exp (z i)))) := by
  rw [← rank_sub_relations]
  exact b.rank_shift hF z a ha hne

/-- If the old columns are independent modulo A, failure after one
extension gives an integral relation involving the new column. -/
theorem dependent_column (A : Submodule ℚ ℂ) (z : Option ι → ℂ)
    (hz : LinearIndependent ℚ (A.mkQ ∘ z ∘ some))
    (hf : ¬ LinearIndependent ℚ (A.mkQ ∘ z)) :
    ∃ n : ℤ, n ≠ 0 ∧ ∃ m : ι → ℤ, n • z none + row m (z ∘ some) ∈ A := by
  rw [rows_iff] at hf
  push Not at hf
  obtain ⟨v,hv,hv'⟩ := hf
  let m := v ∘ some
  have h : v none • z none + row m (z ∘ some) ∈ A := by
    simpa only [row, Fintype.sum_option, Function.comp_apply, m] using hv
  refine ⟨v none,?_,m,h⟩
  intro he
  have hm := (rows_iff A (z ∘ some)).mp hz m (by simpa [he] using h)
  apply hv'
  funext i
  cases i with
  | none => exact he
  | some j => exact congrFun hm j

theorem Base.dependent_character (b : Base A S) (z : Option ι → ℂ)
    (hz : LinearIndependent ℚ (A.mkQ ∘ z ∘ some))
    (hf : ¬ LinearIndependent ℚ (A.mkQ ∘ z)) :
    ∃ n : ℤ, n ≠ 0 ∧ ∃ m : ι → ℤ, (Complex.exp (z none)) ^ n *
      character m (Complex.exp ∘ z ∘ some) ∈ Complex.exp '' (A : Set ℂ) := by
  obtain ⟨n,hn,m,hm⟩ := dependent_column A z hz hf
  have he := (b.exp_mem_exp _).mpr hm
  rw [Complex.exp_add, zsmul_eq_mul, Complex.exp_int_mul, exp_row] at he
  exact ⟨n,hn,m,he⟩

end SEAC.Rel
