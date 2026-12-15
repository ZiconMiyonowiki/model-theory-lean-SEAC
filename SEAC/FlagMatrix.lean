import SEAC.FlagAdditive

/-!
# Integer matrices and synchronous image degree
-/

noncomputable section
namespace SEAC.Flag
open Set Cardinal
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ]

open IntermediateField

def matrixOf (f : Rows κ ι) (i : κ) : Row ι := f (Pi.single i 1)

omit [Fintype ι] in
theorem matrixOf_independent {f : Rows κ ι} (hf : Function.Injective f) :
    LinearIndependent ℤ (matrixOf f) := by
  rw [Fintype.linearIndependent_iff]
  intro m hm i
  have h : f m = f 0 := by
    rw [map_zero,decompose]
    exact hm
  exact congrFun (hf h) i

omit [Fintype ι] in
theorem matrixOf_span (f : Rows κ ι) :
    Submodule.span ℤ (range (matrixOf f)) = LinearMap.range f := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨_,rfl⟩
  · rintro _ ⟨m,rfl⟩
    rw [decompose]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self (f := matrixOf f) i))

theorem basis_projection (K : Base) (X : ι → ℂ) {Y : ι → ℂ} (hy : ∀ i, Y i ≠ 0)
    (U : Lattice ι) :
    ∃ M : Fin (rank U) → Row ι, LinearIndependent ℤ M ∧
      Submodule.span ℤ (range M) = U ∧
      dim K X Y U = td K (range (rowAdd X ∘ M) ∪ range (rowMul Y ∘ M)) := by
  obtain ⟨g,hi,hg⟩ := basis_rows U
  refine ⟨matrixOf g,matrixOf_independent hi,(matrixOf_span g).trans hg,?_⟩
  exact (congrArg (dim K X Y) hg.symm).trans (dim_range K X hy g)

def matrixMap (M : κ → Row ι) : Rows κ ι where
  toFun m := ∑ i, m i • M i
  map_add' m n := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' k m := by simp [Finset.smul_sum,mul_smul]

omit [Fintype ι] in
theorem matrixOf_map (M : κ → Row ι) : matrixOf (matrixMap M) = M := by
  funext i
  change (∑ j, (Pi.single i 1 : Row κ) j • M j) = M i
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [Pi.single_eq_of_ne h]
  · simp

theorem matrix_projection (K : Base) (X : ι → ℂ) {Y : ι → ℂ} (hy : ∀ i, Y i ≠ 0)
    (M : κ → Row ι) :
    dim K X Y (Submodule.span ℤ (range M)) =
      td K (range (rowAdd X ∘ M) ∪ range (rowMul Y ∘ M)) := by
  have h : dim K X Y (Submodule.span ℤ (range (matrixOf (matrixMap M)))) =
      td K (range (rowAdd X ∘ matrixOf (matrixMap M)) ∪
        range (rowMul Y ∘ matrixOf (matrixMap M))) := by
    rw [matrixOf_span]
    exact dim_range K X hy (matrixMap M)
  rwa [matrixOf_map] at h

end SEAC.Flag
