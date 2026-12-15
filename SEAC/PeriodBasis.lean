import SEAC.Pivot

/-!
# Uniqueness of the rational coordinates, including the period
-/

noncomputable section
namespace SEAC.Pos
open Set

variable {κ η : Type} [Fintype κ] [Fintype η] {A : Submodule ℚ ℂ}
  {a : η → ℂ} {u : κ → ℂ}

theorem base_independent (ha : Parameters A a)
    (hi : LinearIndependent ℚ (A.mkQ ∘ u)) :
    LinearIndependent ℚ (line.mkQ ∘ Sum.elim u a) := by
  rw [Rel.rows_iff]
  intro m hm
  have he : Rel.row m (Sum.elim u a) =
      Rel.row (m ∘ Sum.inl) u + Rel.row (m ∘ Sum.inr) a := by
    simp [Rel.row,Fintype.sum_sum_type]
  rw [he] at hm
  have hline : line ≤ A := Submodule.span_le.mpr (singleton_subset_iff.mpr ha.period)
  have hu : Rel.row (m ∘ Sum.inl) u ∈ A := by
    have had : Rel.row (m ∘ Sum.inr) a ∈ A :=
      A.sum_mem fun i _ => zsmul_mem (ha.mem i) _
    simpa using A.sub_mem (hline hm) had
  have hm₁ := (Rel.rows_iff _ _).mp hi _ hu
  rw [hm₁] at hm
  have hm₂ := (Rel.rows_iff _ _).mp ha.ind (m ∘ Sum.inr) (by
    simpa [Rel.row] using hm)
  funext i
  cases i with
  | inl j => exact congrFun hm₁ j
  | inr j => exact congrFun hm₂ j

theorem dot_sum (u : κ → ℂ) (a : η → ℂ) (q : κ ⊕ η → ℚ) :
    dot (Sum.elim u a) q = dot u (q ∘ Sum.inl) + dot a (q ∘ Sum.inr) := by
  simp [dot,Fintype.sum_sum_type]

theorem dot_mem_line (hi : LinearIndependent ℚ (line.mkQ ∘ u))
    (q : κ → ℚ) (h : dot u q ∈ line) : q = 0 := by
  apply funext
  apply (Fintype.linearIndependent_iff.mp hi q)
  have he : line.mkQ (dot u q) = 0 := by
    rwa [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  simpa only [dot,map_sum,map_smul,Function.comp_apply] using he

theorem dot_unique (hi : LinearIndependent ℚ (line.mkQ ∘ u))
    {q : κ → ℚ} {r : ℚ} (h : dot u q + r • Rel.tau = 0) :
    q = 0 ∧ r = 0 := by
  have hr : r • Rel.tau ∈ line := Submodule.smul_mem _ _ (Submodule.subset_span (mem_singleton _))
  have hq := dot_mem_line hi q (by rw [eq_neg_of_add_eq_zero_left h]; exact line.neg_mem hr)
  refine ⟨hq,?_⟩
  rw [hq] at h
  have hh : r • Rel.tau = 0 := by simpa [dot] using h
  exact (smul_eq_zero.mp hh).resolve_right Rel.tau_ne_zero

theorem dot_eq_iff (hi : LinearIndependent ℚ (line.mkQ ∘ u))
    {q q' : κ → ℚ} {r r' : ℚ}
    (h : dot u q + r • Rel.tau = dot u q' + r' • Rel.tau) :
    q = q' ∧ r = r' := by
  have he : dot u (q-q') + (r-r') • Rel.tau = 0 := by
    rw [sub_smul, show dot u (q-q') = dot u q - dot u q' by
      simp [dot,sub_smul,Finset.sum_sub_distrib],sub_add_sub_comm,sub_eq_zero]
    exact h
  simpa only [sub_eq_zero] using dot_unique hi he

end SEAC.Pos
