import SEAC.RelLogs

/-!
# Extending the algebraic logarithms to an adapted rational basis
-/

noncomputable section
namespace SEAC.Rel
open Set Module Cardinal
open scoped Classical

/-- The first set is a basis of Aalg and the second a basis of A.
The complement of the first set in the second carries no assertion of algebraic independence. -/
structure Adapted (A : Submodule ℚ ℂ) (T U : Set ℂ) : Prop where
  mem_tau : tau ∈ T
  subset : T ⊆ U
  linear : LinearIndepOn ℚ id U
  alg_span : Submodule.span ℚ T = Aalg A
  span : Submodule.span ℚ U = A

variable {A : Submodule ℚ ℂ} {T U : Set ℂ}

theorem exists_adapted (ht : tau ∈ A) : ∃ T U : Set ℂ, Adapted A T U := by
  have h : LinearIndepOn ℚ id {tau} := (linearIndepOn_singleton_iff ℚ).mpr tau_ne_zero
  have h₁ : ({tau} : Set ℂ) ⊆ Aalg A := singleton_subset_iff.mpr ⟨ht,tau_algLogs⟩
  let T := h.extend h₁
  have hT : LinearIndepOn ℚ id T := h.linearIndepOn_extend h₁
  have h₂ : T ⊆ A := fun _ hx => (h.extend_subset h₁ hx).1
  refine ⟨T,hT.extend h₂,h.subset_extend h₁ (mem_singleton tau),hT.subset_extend h₂,
    hT.linearIndepOn_extend h₂,?_,?_⟩
  · exact (h.span_extend_eq_span h₁).trans (Submodule.span_eq _)
  · exact (hT.span_extend_eq_span h₂).trans (Submodule.span_eq _)

theorem Adapted.alg_subset (h : Adapted A T U) : T ⊆ Aalg A := by
  rw [← h.alg_span]
  exact Submodule.subset_span

theorem Adapted.subset_A (h : Adapted A T U) : U ⊆ A := by
  rw [← h.span]
  exact Submodule.subset_span

theorem Adapted.independent (h : Adapted A T U) (sc : SC) :
    AlgebraicIndependent ℚ (Subtype.val : T → ℂ) :=
  sc.logs_of_mem (h.linear.mono h.subset) (fun i => (h.alg_subset i.property).2)

theorem Adapted.nonalg (h : Adapted A T U) {x : ℂ} (hx : x ∈ U \ T) :
    ¬ IsAlgebraic ℚ (Complex.exp x) := by
  intro he
  have hm : x ∈ Submodule.span ℚ T := by
    rw [h.alg_span, mem_Aalg]
    exact ⟨h.subset_A hx.1, he⟩
  exact hx.2 (((h.linear.mono h.subset).mem_span_iff_id).mp hm
    (h.linear.mono (insert_subset hx.1 h.subset)))

theorem Adapted.finite [FiniteDimensional ℚ A] (h : Adapted A T U) :
    T.Finite ∧ U.Finite := by
  let b := finBasis ℚ A
  have hm : U ⊆ Submodule.span ℚ (range (A.subtype ∘ b)) := by
    rw [basis_span]
    exact h.subset_A
  obtain ⟨hf,_⟩ := exists_finite_card_le_of_finite_of_linearIndependent_of_span
    (finite_range _) h.linear hm
  exact ⟨hf.subset h.subset,hf⟩

end SEAC.Rel
