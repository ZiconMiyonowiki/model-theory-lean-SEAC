import SEAC.RelRank

/-!
# Choosing the rational space before choosing any points

Natural subtraction is exact in the comparison. The proof of
`Minimal.growth` first checks nonnegativity of both actual differences
from the absolute Schanuel inequality.
-/

noncomputable section
namespace SEAC.Rel
open Set Module Cardinal
open scoped Classical

def deg (F : IntermediateField ℚ ℂ) := (Algebra.trdeg ℚ F).toNat

theorem cast_deg (F : IntermediateField ℚ ℂ) [h : FinTrdeg ℚ F] :
    (deg F : Cardinal) = Algebra.trdeg ℚ F :=
  cast_toNat_of_lt_aleph0 (finTrdeg_iff_trdeg.mp h)

def delta (A : Submodule ℚ ℂ) := deg (field A) - finrank ℚ A

theorem SC.finrank_le_deg (sc : SC) (A : Submodule ℚ ℂ) [FiniteDimensional ℚ A] :
    finrank ℚ A ≤ deg (field A) := by
  have : FinTrdeg ℚ (field A) := field_finite A
  have H := sc.space A
  rw [← cast_deg] at H
  exact_mod_cast H

/-- `A` minimizes the predimension over spaces containing the data `P`. -/
structure Minimal (A : Submodule ℚ ℂ) (P : Set ℂ) : Prop where
  finite : FiniteDimensional ℚ A
  contains : P ⊆ A
  least : ∀ B : Submodule ℚ ℂ, FiniteDimensional ℚ B → P ⊆ B → delta A ≤ delta B

theorem exists_minimal {P : Set ℂ} (hP : P.Finite) :
    ∃ A : Submodule ℚ ℂ, Minimal A P := by
  let p (n : ℕ) := ∃ A : Submodule ℚ ℂ, FiniteDimensional ℚ A ∧ P ⊆ A ∧ delta A = n
  have hp : ∃ n, p n := ⟨_, Submodule.span ℚ P, FiniteDimensional.span_of_finite ℚ hP,
      Submodule.subset_span, rfl⟩
  obtain ⟨A,hA,ha,he⟩ := Nat.find_spec hp
  refine ⟨A,hA,ha,fun B hB hb => ?_⟩
  rw [he]
  exact Nat.find_min' hp ⟨B,hB,hb,rfl⟩

variable {A : Submodule ℚ ℂ} {P S : Set ℂ}

theorem Minimal.growth (h : Minimal A P) (sc : SC) (hS : S.Finite) :
    Algebra.trdeg ℚ (field A) + (finrank ℚ (Submodule.span ℚ (A.mkQ '' S)) : Cardinal) ≤
      Algebra.trdeg ℚ (field (A ⊔ Submodule.span ℚ S)) := by
  have : FiniteDimensional ℚ A := h.finite
  have : FiniteDimensional ℚ (Submodule.span ℚ S) :=
    FiniteDimensional.span_of_finite ℚ hS
  let B := A ⊔ Submodule.span ℚ S
  have hB : FiniteDimensional ℚ B := inferInstance
  have h₁ := sc.finrank_le_deg A
  have h₂ := sc.finrank_le_deg B
  have h₃ := h.least B hB (fun _ hx => (show A ≤ B from le_sup_left) (h.contains hx))
  have h₄ : finrank ℚ B = finrank ℚ A + finrank ℚ (Submodule.span ℚ (A.mkQ '' S)) :=
    rank_incr A hS
  unfold delta at h₃
  have h₅ : deg (field A) + finrank ℚ (Submodule.span ℚ (A.mkQ '' S)) ≤ deg (field B) := by
    omega
  have : FinTrdeg ℚ (field A) := field_finite A
  have : FinTrdeg ℚ (field B) := field_finite B
  rw [← cast_deg (field A), ← cast_deg (field B), ← Nat.cast_add]
  exact_mod_cast h₅

/-- The relative inequality, simultaneously for every finite set `S`. -/
theorem Minimal.bound (h : Minimal A P) (sc : SC) (hS : S.Finite) :
    (finrank ℚ (Submodule.span ℚ (A.mkQ '' S)) : Cardinal) ≤
      Algebra.trdeg (K A) (IntermediateField.adjoin (K A) (S ∪ Complex.exp '' S)) := by
  have : FiniteDimensional ℚ A := h.finite
  have H := (h.growth sc hS).trans (trdeg_mono (field_sup_span_le A S))
  rw [trdeg_closed, trdeg_over, show Algebra.trdeg ℚ (K A) =
    Algebra.trdeg ℚ (field A) from trdeg_closed _] at H
  rw [add_comm, add_comm (Algebra.trdeg ℚ (field A))] at H
  exact (add_le_add_iff_of_lt_aleph0 (finTrdeg_iff_trdeg.mp (field_finite A))).mp H

end SEAC.Rel
