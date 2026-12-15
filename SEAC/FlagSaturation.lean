import SEAC.FlagRational
import SEAC.FlagLine

/-!
# Saturation preserves rank and synchronous transcendence degree
-/

noncomputable section
namespace SEAC.Flag
open Set Cardinal IntermediateField
open scoped Classical

variable {ι κ : Type}

theorem rational_span (M : κ → Row ι) :
    rational (Submodule.span ℤ (range M)) = Submodule.span ℚ (range (ratRow ∘ M)) := by
  apply le_antisymm
  · apply rational_le.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact mem_integral.mpr (Submodule.subset_span ⟨i,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact mem_integral.mp (le_integral_rational _ (Submodule.subset_span (mem_range_self i)))

variable [Fintype ι]

theorem rank_rational (U : Lattice ι) :
    Module.finrank ℚ (rational U) = rank U := by
  obtain ⟨g,hi,hg⟩ := basis_rows U
  have h := (LinearIndependent.iff_fractionRing ℤ ℚ).mp
    ((matrixOf_independent hi).map' ratRow (LinearMap.ker_eq_bot.mpr ratRow_injective))
  have hm := (matrixOf_span g).trans hg
  calc
    _ = Module.finrank ℚ (rational (Submodule.span ℤ (range (matrixOf g)))) :=
      congrArg (fun L => Module.finrank ℚ (rational L)) hm.symm
    _ = rank U := by rw [rational_span,finrank_span_eq_card h,Fintype.card_fin]

theorem rank_integral (P : QSpace ι) : rank (integral P) = Module.finrank ℚ P := by
  rw [← rank_rational,rational_integral]

theorem rank_sat (U : Lattice ι) : rank (integral (rational U)) = rank U := by
  rw [rank_integral,rank_rational]

theorem dim_sat (K : Base) (X Y : ι → ℂ) (U : Lattice ι) :
    dim K X Y (integral (rational U)) = dim K X Y U := by
  apply le_antisymm _ (dim_mono K X Y (le_integral_rational U))
  apply td_le_alg
  rintro _ (⟨v,hv,rfl⟩|⟨v,hv,rfl⟩)
  · obtain ⟨m,hm,hmv⟩ := saturation_iff.mp hv
    apply line_add (u := m • v) ⟨m,hm,1,(one_smul _ _).symm⟩
    exact alg_mem (subset_adjoin K _ (Or.inl ⟨_,hmv,rfl⟩))
  · obtain ⟨m,hm,hmv⟩ := saturation_iff.mp hv
    apply line_mul (u := m • v) ⟨m,hm,1,(one_smul _ _).symm⟩
    exact alg_mem (subset_adjoin K _ (Or.inr ⟨_,hmv,rfl⟩))

theorem rotund_iff_all (K : Base) (X Y : ι → ℂ) :
    Rotund K X Y ↔ ∀ U : Lattice ι, (rank U : Cardinal) ≤ dim K X Y U := by
  refine ⟨fun h U => ?_,fun h U _ => h U⟩
  simpa only [rank_sat,dim_sat] using h _ (sat_integral (rational U))

def qDim (K : Base) (X Y : ι → ℂ) (P : QSpace ι) : Cardinal := dim K X Y (integral P)

theorem qDim_rational (K : Base) (X Y : ι → ℂ) (U : Lattice ι) :
    qDim K X Y (rational U) = dim K X Y U := dim_sat K X Y U

def rowSpace (M : κ → Row ι) : QSpace ι := Submodule.span ℚ (range (ratRow ∘ M))

theorem rank_rowSpace (M : κ → Row ι) :
    Module.finrank ℚ (rowSpace M) = rank (Submodule.span ℤ (range M)) := by
  rw [rowSpace,← rational_span,rank_rational]

variable [Fintype κ]

theorem qDim_matrix (K : Base) (X : ι → ℂ) {Y : ι → ℂ} (hy : ∀ i, Y i ≠ 0)
    (M : κ → Row ι) :
    qDim K X Y (rowSpace M) =
      td K (range (rowAdd X ∘ M) ∪ range (rowMul Y ∘ M)) := by
  rw [rowSpace,← rational_span,qDim_rational,matrix_projection K X hy M]

theorem rowSpace_basis (P : QSpace ι) :
    ∃ M : Fin (Module.finrank ℚ P) → Row ι, LinearIndependent ℤ M ∧
      Submodule.span ℤ (range M) = integral P ∧ rowSpace M = P := by
  rw [← rank_integral]
  obtain ⟨g,hi,hg⟩ := basis_rows (integral P)
  have he := (matrixOf_span g).trans hg
  exact ⟨matrixOf g,matrixOf_independent hi,he,by
    rw [rowSpace,← rational_span,he,rational_integral]⟩

end SEAC.Flag
