import SEAC.RelDelta
import SEAC.RelFinite
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# A simultaneous relative Schanuel bound over prescribed finite data

The choice of the base precedes the tuple and its length. The field can
also be required to contain any given field of finite transcendence degree.
-/

noncomputable section
namespace SEAC.Rel
open Set Module Cardinal
open scoped Classical

def tau : ℂ := 2 * (Real.pi : ℂ) * Complex.I

theorem exp_tau : Complex.exp tau = 1 := Complex.exp_two_pi_mul_I

theorem tau_ne_zero : tau ≠ 0 := by
  have h : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  exact mul_ne_zero (mul_ne_zero two_ne_zero h) Complex.I_ne_zero

theorem K_isAlgClosed (A : Submodule ℚ ℂ) : IsAlgClosed (K A) := by
  change IsAlgClosed (algebraicClosure (field A) ℂ)
  exact IsAlgClosure.isAlgClosed (field A)

structure Base (A : Submodule ℚ ℂ) (S : Set ℂ) : Prop where
  finite : FiniteDimensional ℚ A
  contains : S ⊆ A
  mem_tau : tau ∈ A
  bound : ∀ {T : Set ℂ}, T.Finite → (finrank ℚ (Submodule.span ℚ (A.mkQ '' T)) : Cardinal) ≤
    Algebra.trdeg (K A) (IntermediateField.adjoin (K A) (T ∪ Complex.exp '' T))

variable {A : Submodule ℚ ℂ} {S T : Set ℂ} {F : IntermediateField ℚ ℂ}

theorem Minimal.base (h : Minimal A (insert tau S)) (sc : SC) : Base A S :=
  ⟨h.finite, fun _ hx => h.contains (mem_insert_of_mem _ hx),
    h.contains (mem_insert _ _), fun hT => h.bound sc hT⟩

theorem exists_base_min (sc : SC) (hS : S.Finite) :
    ∃ A : Submodule ℚ ℂ, Minimal A (insert tau S) ∧ Base A S := by
  obtain ⟨A,h⟩ := exists_minimal (hS.insert tau)
  exact ⟨A, h, h.base sc⟩

theorem exists_base (sc : SC) (hS : S.Finite) :
    ∃ A : Submodule ℚ ℂ, Base A S := by
  obtain ⟨A,_,ha⟩ := exists_base_min sc hS
  exact ⟨A,ha⟩

theorem Base.weaken (b : Base A S) (h : T ⊆ S) : Base A T :=
  { b with contains := h.trans b.contains }

theorem Base.finite_K (b : Base A S) : FinTrdeg ℚ (K A) :=
  @K_finite A b.finite

theorem sub_K (A : Submodule ℚ ℂ) : (A : Set ℂ) ⊆ K A :=
  fun _ hx => le_closed (field A) (mem_generated hx)

theorem exp_sub_K (A : Submodule ℚ ℂ) : Complex.exp '' (A : Set ℂ) ⊆ K A := by
  rintro _ ⟨_,hx,rfl⟩
  exact le_closed (field A) (exp_mem_generated hx)

theorem mem_K {x : ℂ} (hx : x ∈ A) : x ∈ K A ∧ Complex.exp x ∈ K A :=
  ⟨sub_K A hx, exp_sub_K A ⟨x,hx,rfl⟩⟩

theorem Base.contains_K (b : Base A S) : S ⊆ K A := b.contains.trans (sub_K A)

theorem exists_base_over (sc : SC) (F : IntermediateField ℚ ℂ) [FinTrdeg ℚ F]
    (hS : S.Finite) : ∃ A : Submodule ℚ ℂ, Base A S ∧ F ≤ K A := by
  obtain ⟨T,hT,_,hF⟩ := finite_parameters F
  obtain ⟨A,b⟩ := exists_base sc (hS.union hT)
  refine ⟨A, b.weaken subset_union_left, hF.trans (closed_mono ?_)⟩
  exact IntermediateField.adjoin_le_iff.mpr (fun _ hx => mem_generated (b.contains (Or.inr hx)))

variable {ι : Type}

theorem Base.rank (b : Base A S) [Finite ι] (z : ι → ℂ) :
    (finrank ℚ (Submodule.span ℚ (range (A.mkQ ∘ z))) : Cardinal) ≤ Algebra.trdeg (K A)
      (IntermediateField.adjoin (K A) (range z ∪ range (Complex.exp ∘ z))) := by
  rw [range_comp, range_comp]
  exact b.bound (finite_range z)

theorem Base.rank_over (b : Base A S) (hF : F ≤ K A) [Finite ι] (z : ι → ℂ) :
    (finrank ℚ (Submodule.span ℚ (range (A.mkQ ∘ z))) : Cardinal) ≤ Algebra.trdeg F
      (IntermediateField.adjoin F (range z ∪ range (Complex.exp ∘ z))) :=
  (b.rank z).trans (trdeg_adjoin_antitone hF _)

theorem Base.full (b : Base A S) [Fintype ι] (z : ι → ℂ)
    (hz : LinearIndependent ℚ (A.mkQ ∘ z)) :
    (Fintype.card ι : Cardinal) ≤ Algebra.trdeg (K A)
      (IntermediateField.adjoin (K A) (range z ∪ range (Complex.exp ∘ z))) := by
  rw [← finrank_span_eq_card hz]
  exact b.rank z

theorem Base.full_over (b : Base A S) (hF : F ≤ K A) [Fintype ι] (z : ι → ℂ)
    (hz : LinearIndependent ℚ (A.mkQ ∘ z)) :
    (Fintype.card ι : Cardinal) ≤ Algebra.trdeg F
      (IntermediateField.adjoin F (range z ∪ range (Complex.exp ∘ z))) :=
  (b.full z hz).trans (trdeg_adjoin_antitone hF _)

end SEAC.Rel
