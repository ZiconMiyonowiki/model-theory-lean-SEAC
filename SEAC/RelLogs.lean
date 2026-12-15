import SEAC.RelBase

/-!
# The second use of Schanuel

The algebraic independence here concerns the logarithms of algebraic
numbers. No assumption about the other vectors in an adapted basis is made.
-/

noncomputable section
namespace SEAC.Rel
open Set Module Cardinal
open scoped Classical

def algLogs : Submodule ℚ ℂ where
  carrier := {x | Complex.exp x ∈ algebraicClosure ℚ ℂ}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change Complex.exp (x + y) ∈ algebraicClosure ℚ ℂ
    rw [Complex.exp_add]
    exact mul_mem hx hy
  smul_mem' := by
    intro q x hx
    change Complex.exp (q • x) ∈ algebraicClosure ℚ ℂ
    rw [mem_algebraicClosure_iff]
    refine IsAlgebraic.of_pow q.den_pos ?_
    rw [exp_rat_pow, ← mem_algebraicClosure_iff]
    exact zpow_mem hx q.num

theorem mem_algLogs (x : ℂ) : x ∈ algLogs ↔ IsAlgebraic ℚ (Complex.exp x) :=
  mem_algebraicClosure_iff

def Aalg (A : Submodule ℚ ℂ) := A ⊓ algLogs

theorem mem_Aalg (A : Submodule ℚ ℂ) (x : ℂ) :
    x ∈ Aalg A ↔ x ∈ A ∧ IsAlgebraic ℚ (Complex.exp x) :=
  and_congr_right' (mem_algLogs x)

theorem tau_algLogs : tau ∈ algLogs := by
  change Complex.exp tau ∈ algebraicClosure ℚ ℂ
  rw [exp_tau]
  exact one_mem _

theorem SC.logs_finite (sc : SC) {ι : Type} [Finite ι] {z : ι → ℂ}
    (hz : LinearIndependent ℚ z) (he : ∀ i, IsAlgebraic ℚ (Complex.exp (z i))) :
    AlgebraicIndependent ℚ z := by
  let F := IntermediateField.adjoin ℚ (range z)
  have h : IntermediateField.adjoin ℚ (range z ∪ range (Complex.exp ∘ z)) ≤ closed F := by
    refine IntermediateField.adjoin_le_iff.mpr (union_subset ?_ ?_)
    · exact fun _ hx => le_closed F (IntermediateField.subset_adjoin _ _ hx)
    · rintro _ ⟨i,rfl⟩
      exact mem_closed.mpr ((he i).tower_top F)
  have H := ((sc.tuple z).trans (trdeg_mono h)).trans (trdeg_closed _).le
  let : Fintype ι := Fintype.ofFinite ι
  rw [finrank_span_eq_card hz] at H
  apply independent_of_trdeg ℚ z
  rw [mk_fintype]
  exact H

/-- Algebraic independence follows for any family by finite character. -/
theorem SC.logs (sc : SC) {ι : Type*} {z : ι → ℂ}
    (hz : LinearIndependent ℚ z) (he : ∀ i, IsAlgebraic ℚ (Complex.exp (z i))) :
    AlgebraicIndependent ℚ z := by
  apply algebraicIndependent_of_finite_type
  intro t ht
  let : Fintype t := ht.fintype
  let e := Fintype.equivFin t
  have hz' := hz.comp ((Subtype.val : t → ι) ∘ e.symm)
    (Subtype.val_injective.comp e.symm.injective)
  have H := sc.logs_finite hz' (fun i => he _)
  simpa only [Function.comp_def, Equiv.symm_apply_apply] using H.comp e e.injective

theorem SC.logs_of_mem (sc : SC) {ι : Type*} {z : ι → ℂ}
    (hz : LinearIndependent ℚ z) (he : ∀ i, z i ∈ algLogs) :
    AlgebraicIndependent ℚ z :=
  sc.logs hz (fun i => (mem_algLogs _).mp (he i))

theorem SC.basis_logs (sc : SC) (A : Submodule ℚ ℂ) {ι : Type*}
    (b : Basis ι ℚ (Aalg A)) : AlgebraicIndependent ℚ ((Aalg A).subtype ∘ b) :=
  sc.logs_of_mem (b.linearIndependent.map' (Aalg A).subtype
    (LinearMap.ker_eq_bot.mpr (Aalg A).injective_subtype)) (fun i => (b i).property.2)

end SEAC.Rel
