import Mathlib.FieldTheory.FinTrdeg
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.Analysis.Complex.Exponential
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The Schanuel input and generated subfields of the complex numbers

The only arithmetic input is the numerical inequality for rationally
linearly independent tuples, used as a proposition throughout.
-/

noncomputable section
namespace SEAC.Rel
open Set Module Cardinal
open scoped Classical

def SC : Prop := ∀ (n : ℕ) (z : Fin n → ℂ), LinearIndependent ℚ z →
    (n : Cardinal) ≤ Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z)))

/-- Adjoin the additive and exponential coordinates of a set. -/
def generated (s : Set ℂ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ (s ∪ Complex.exp '' s)

def field (A : Submodule ℚ ℂ) : IntermediateField ℚ ℂ := generated A

/-- The relative algebraic closure inside the given complex field. -/
def closed (F : IntermediateField ℚ ℂ) : IntermediateField ℚ ℂ :=
  (algebraicClosure F ℂ).restrictScalars ℚ

def K (A : Submodule ℚ ℂ) := closed (field A)

def over (F : IntermediateField ℚ ℂ) (s : Set ℂ) : IntermediateField ℚ ℂ :=
  (IntermediateField.adjoin F s).restrictScalars ℚ

variable {S T : Set ℂ} {F L : IntermediateField ℚ ℂ}

theorem generated_mono (h : S ⊆ T) : generated S ≤ generated T :=
  IntermediateField.adjoin.mono _ _ _ (Set.union_subset_union h (Set.image_mono h))

theorem mem_generated {x : ℂ} (hx : x ∈ S) : x ∈ generated S :=
  IntermediateField.subset_adjoin _ _ (Or.inl hx)

theorem exp_mem_generated {x : ℂ} (hx : x ∈ S) : Complex.exp x ∈ generated S :=
  IntermediateField.subset_adjoin _ _ (Or.inr ⟨_,hx,rfl⟩)

theorem le_closed (F : IntermediateField ℚ ℂ) : F ≤ closed F := by
  intro x hx
  exact (algebraicClosure F ℂ).algebraMap_mem ⟨x,hx⟩

theorem mem_closed {x : ℂ} : x ∈ closed F ↔ IsAlgebraic F x :=
  mem_algebraicClosure_iff

theorem le_over (F : IntermediateField ℚ ℂ) (S : Set ℂ) : F ≤ over F S :=
  fun x hx => IntermediateField.adjoin.algebraMap_mem F S ⟨x,hx⟩

theorem subset_over (F : IntermediateField ℚ ℂ) (S : Set ℂ) : S ⊆ over F S :=
  IntermediateField.subset_adjoin F S

theorem over_le (hF : F ≤ L) (hS : S ⊆ L) : over F S ≤ L :=
  IntermediateField.adjoin_le_subfield F S
    (K := L.toSubfield) (by rintro _ ⟨x,rfl⟩; exact hF x.2) hS

theorem trdeg_mono (h : F ≤ L) : Algebra.trdeg ℚ F ≤ Algebra.trdeg ℚ L :=
  trdeg_le_of_injective (IntermediateField.inclusion h) (IntermediateField.inclusion h).injective

theorem trdeg_closed (F : IntermediateField ℚ ℂ) :
    Algebra.trdeg ℚ (closed F) = Algebra.trdeg ℚ F := by
  change Algebra.trdeg ℚ (algebraicClosure F ℂ) = _
  rw [← trdeg_add_eq ℚ F, trdeg_eq_zero (R := F), add_zero]

theorem trdeg_over (F : IntermediateField ℚ ℂ) (S : Set ℂ) :
    Algebra.trdeg ℚ (over F S) =
      Algebra.trdeg ℚ F + Algebra.trdeg F (IntermediateField.adjoin F S) :=
  (trdeg_add_eq ℚ F (A := IntermediateField.adjoin F S)).symm

theorem finite_adjoin {k : Type} [Field k] [Algebra k ℂ] {S : Set ℂ}
    (hS : S.Finite) : FinTrdeg k (IntermediateField.adjoin k S) := by
  let : Algebra.EssFiniteType k (IntermediateField.adjoin k S) :=
    IntermediateField.essFiniteType_iff.mpr (IntermediateField.fg_adjoin_of_finite hS)
  infer_instance

theorem finite_generated (hS : S.Finite) : FinTrdeg ℚ (generated S) :=
  finite_adjoin (hS.union (hS.image Complex.exp))

theorem closed_closed (F : IntermediateField ℚ ℂ) : closed (closed F) = closed F := by
  ext x
  constructor
  · intro hx
    change x ∈ algebraicClosure (algebraicClosure F ℂ) ℂ at hx
    rw [algebraicClosure.algebraicClosure_eq_bot] at hx
    obtain ⟨z,rfl⟩ := IntermediateField.mem_bot.mp hx
    exact z.2
  · exact fun hx => le_closed (closed F) hx

theorem closed_mono (h : F ≤ L) : closed F ≤ closed L := by
  let : Algebra F L := (IntermediateField.inclusion h).toAlgebra
  let : IsScalarTower F L ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact fun _ hx => mem_closed.mpr ((mem_closed.mp hx).tower_top L)

theorem exp_rat_pow (q : ℚ) (x : ℂ) :
    Complex.exp (q • x) ^ q.den = Complex.exp x ^ q.num := by
  rw [← Complex.exp_nat_mul, ← Complex.exp_int_mul, Rat.smul_def, Rat.cast_def]
  have hd : (q.den : ℂ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  rw [← mul_assoc, mul_div_cancel₀ _ hd]

end SEAC.Rel
