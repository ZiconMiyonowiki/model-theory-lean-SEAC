import SEAC.RelFields

/-!
# Rational spans and algebraic exponentials

Taking a rational multiple only requires extraction of a nonzero
natural root, so the relative algebraic closure suffices.
-/

noncomputable section
namespace SEAC.Rel
open Set Module Cardinal
open scoped Classical

def expSpace (F : IntermediateField ℚ ℂ) : Submodule ℚ ℂ where
  carrier := {x | Complex.exp x ∈ closed F}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change Complex.exp (x+y) ∈ closed F
    rw [Complex.exp_add]
    exact (closed F).mul_mem hx hy
  smul_mem' := by
    intro q x hx
    apply mem_closed.mpr
    refine IsAlgebraic.of_pow q.den_pos ?_
    rw [exp_rat_pow]
    change Complex.exp x ∈ closed F at hx
    exact mem_closed.mp (zpow_mem hx q.num)

theorem mem_expSpace {F : IntermediateField ℚ ℂ} {x : ℂ} :
    x ∈ expSpace F ↔ IsAlgebraic F (Complex.exp x) := mem_closed

theorem span_exp {F : IntermediateField ℚ ℂ} {s : Set ℂ}
    (hs : ∀ x ∈ s, Complex.exp x ∈ F) :
    Submodule.span ℚ s ≤ expSpace F :=
  Submodule.span_le.mpr (fun x hx => le_closed F (hs x hx))

theorem span_generated_le (s : Set ℂ) :
    field (Submodule.span ℚ s) ≤ closed (generated s) := by
  refine IntermediateField.adjoin_le_iff.mpr (Set.union_subset ?_ ?_)
  · have h : Submodule.span ℚ s ≤ (generated s).toSubmodule :=
      Submodule.span_le.mpr (fun x hx => mem_generated hx)
    exact fun _ hx => le_closed _ (h hx)
  · rintro _ ⟨x,hx,rfl⟩
    exact span_exp (F := generated s) (fun y hy => exp_mem_generated hy) hx

theorem trdeg_span (s : Set ℂ) :
    Algebra.trdeg ℚ (field (Submodule.span ℚ s)) =
      Algebra.trdeg ℚ (generated s) := by
  refine le_antisymm ((trdeg_mono (span_generated_le s)).trans (trdeg_closed _).le) ?_
  exact trdeg_mono (generated_mono (Submodule.subset_span (R := ℚ)))

theorem K_span (s : Set ℂ) :
    K (Submodule.span ℚ s) = closed (generated s) := by
  refine le_antisymm ((closed_mono (span_generated_le s)).trans (closed_closed _).le) ?_
  exact closed_mono (generated_mono (Submodule.subset_span (R := ℚ)))

theorem field_sup_span_le (A : Submodule ℚ ℂ) (s : Set ℂ) :
    field (A ⊔ Submodule.span ℚ s) ≤ closed (over (K A) (s ∪ Complex.exp '' s)) := by
  let F := over (K A) (s ∪ Complex.exp '' s)
  have hF : field A ≤ F := (le_closed _).trans (le_over _ _)
  have hs : generated s ≤ F := IntermediateField.adjoin_le_iff.mpr (subset_over _ _)
  have hadd : A ⊔ Submodule.span ℚ s ≤ F.toSubmodule :=
    sup_le (fun x hx => hF (mem_generated hx))
      (Submodule.span_le.mpr fun _ hx => hs (mem_generated hx))
  have hexp : A ⊔ Submodule.span ℚ s ≤ expSpace F :=
    sup_le (fun _ hx => le_closed F (hF (exp_mem_generated hx)))
      (span_exp (fun _ hx => hs (exp_mem_generated hx)))
  refine IntermediateField.adjoin_le_iff.mpr (Set.union_subset ?_ ?_)
  · exact fun _ hx => le_closed F (hadd hx)
  · rintro _ ⟨x,hx,rfl⟩
    exact hexp hx

end SEAC.Rel
