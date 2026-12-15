import SEAC.FlagSaturation
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The same tests with Mathlib's matrix rank
-/

noncomputable section
namespace SEAC.Flag
open Set Cardinal
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ]


theorem rank_matrix_Q (M : Matrix κ ι ℤ) :
    (M.map (Int.cast : ℤ → ℚ)).rank = Module.finrank ℚ (rowSpace M) := by
  rw [Matrix.rank_eq_finrank_span_row]
  rfl

theorem rank_matrix (M : Matrix κ ι ℤ) :
    M.rank = rank (Submodule.span ℤ (range M)) := by
  rw [← rank_rowSpace M,← rank_matrix_Q M,Matrix.rank_eq_finrank_span_cols,
    Matrix.rank_eq_finrank_span_cols]
  exact (rank_rowSpace M.col).symm

theorem rotund_iff_matrices (K : Base) (X : ι → ℂ) {Y : ι → ℂ} (hy : ∀ i, Y i ≠ 0) :
    Rotund K X Y ↔ ∀ k (M : Matrix (Fin k) ι ℤ), (M.rank : Cardinal) ≤
      td K (range (rowAdd X ∘ M) ∪ range (rowMul Y ∘ M)) := by
  rw [rotund_iff_all]
  constructor
  · intro h k M
    rw [rank_matrix,← matrix_projection K X hy M]
    exact h _
  · intro h U
    obtain ⟨M,_,he,hd⟩ := basis_projection K X hy U
    have e := h _ (Matrix.of M)
    rw [rank_matrix] at e
    change (rank (Submodule.span ℤ (range M)) : Cardinal) ≤ _ at e
    rw [he] at e
    rw [hd]
    exact e

end SEAC.Flag
