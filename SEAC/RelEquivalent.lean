import SEAC.RelFinite

/-!
# Invariance under a change of finite parameters

The finite set may be selected once for the whole parameter field.
All relative transcendence degrees are unchanged, including infinite ones.
-/

noncomputable section
namespace SEAC.Rel
open Set Module Cardinal
open scoped Classical

variable {F L : IntermediateField ℚ ℂ}

theorem over_closed_le (h : F ≤ closed L) (S : Set ℂ) :
    over F S ≤ closed (over L S) :=
  over_le (h.trans (closed_mono (le_over L S)))
    (fun _ hx => le_closed _ (subset_over L S hx))

theorem trdeg_algebraic (h : F ≤ L) (h' : L ≤ closed F) :
    Algebra.trdeg ℚ F = Algebra.trdeg ℚ L :=
  le_antisymm (trdeg_mono h) ((trdeg_mono h').trans (trdeg_closed _).le)

theorem relative_trdeg_eq [FinTrdeg ℚ F] (h : F ≤ L) (h' : L ≤ closed F) (S : Set ℂ) :
    Algebra.trdeg F (IntermediateField.adjoin F S) =
      Algebra.trdeg L (IntermediateField.adjoin L S) := by
  have ho : over F S ≤ over L S := over_le (h.trans (le_over L S)) (subset_over L S)
  have he := trdeg_algebraic ho (over_closed_le h' S)
  rw [trdeg_over, trdeg_over, ← trdeg_algebraic h h',
    add_comm, add_comm (Algebra.trdeg ℚ F)] at he
  exact (add_right_inj_of_lt_aleph0 (finTrdeg_iff_trdeg.mp inferInstance)).mp he

theorem finite_replacement (F : IntermediateField ℚ ℂ) [FinTrdeg ℚ F] :
    ∃ T : Set ℂ, T.Finite ∧ T ⊆ F ∧ ∀ S : Set ℂ,
      Algebra.trdeg (IntermediateField.adjoin ℚ T)
        (IntermediateField.adjoin (IntermediateField.adjoin ℚ T) S) =
          Algebra.trdeg F (IntermediateField.adjoin F S) := by
  obtain ⟨T,hT,ht,hF⟩ := finite_parameters F
  have := finite_adjoin (k := ℚ) hT
  exact ⟨T,hT,ht,relative_trdeg_eq (IntermediateField.adjoin_le_iff.mpr ht) hF⟩

end SEAC.Rel
