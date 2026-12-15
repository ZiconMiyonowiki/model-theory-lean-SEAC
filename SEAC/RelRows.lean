import SEAC.RelShift
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.RingTheory.Localization.Module

/-!
# Integral relations in the additive and multiplicative coordinates

All row coefficients may be negative. The argument uses the actual
kernel of the complex exponential and the inclusion of its period in A.
-/

noncomputable section
namespace SEAC.Rel
open Set Module Cardinal
open scoped Classical

variable {ι : Type} [Fintype ι] {A : Submodule ℚ ℂ} {S : Set ℂ}
  {F : IntermediateField ℚ ℂ}

def row (m : ι → ℤ) (z : ι → ℂ) : ℂ := ∑ i, m i • z i

def character (m : ι → ℤ) (y : ι → ℂ) : ℂ := ∏ i, y i ^ m i

theorem row_eq (m : ι → ℤ) (z : ι → ℂ) : row m z = ∑ i, (m i : ℂ) * z i := by
  simp only [row, zsmul_eq_mul]

theorem exp_row (m : ι → ℤ) (z : ι → ℂ) :
    Complex.exp (row m z) = character m (Complex.exp ∘ z) := by
  simp only [row_eq, Complex.exp_sum, Complex.exp_int_mul, character, Function.comp_apply]

theorem mkQ_row (A : Submodule ℚ ℂ) (z : ι → ℂ) (m : ι → ℤ) :
    A.mkQ (row m z) = ∑ i, m i • (A.mkQ ∘ z) i := by
  simp only [row, map_sum, map_zsmul, Function.comp_apply]

theorem rows_iff (A : Submodule ℚ ℂ) (z : ι → ℂ) :
    LinearIndependent ℚ (A.mkQ ∘ z) ↔ ∀ m : ι → ℤ, row m z ∈ A → m = 0 := by
  rw [← LinearIndependent.iff_fractionRing ℤ ℚ, Fintype.linearIndependent_iff]
  have h (m : ι → ℤ) : (∑ i, m i • (A.mkQ ∘ z) i) = 0 ↔ row m z ∈ A := by
    rw [← mkQ_row, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact ⟨fun H m hm => funext (H m ((h m).mpr hm)),
    fun H m hm i => congrFun (H m ((h m).mp hm)) i⟩

theorem Base.exp_mem_exp (b : Base A S) (x : ℂ) :
    Complex.exp x ∈ Complex.exp '' (A : Set ℂ) ↔ x ∈ A := by
  constructor
  · rintro ⟨y,hy,h⟩
    obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h.symm
    rw [hn]
    apply A.add_mem hy
    rw [← zsmul_eq_mul]
    exact zsmul_mem b.mem_tau n
  · exact fun hx => ⟨x,hx,rfl⟩

theorem Base.character_iff (b : Base A S) (z : ι → ℂ) (m : ι → ℤ) :
    character m (Complex.exp ∘ z) ∈ Complex.exp '' (A : Set ℂ) ↔ row m z ∈ A := by
  rw [← exp_row, b.exp_mem_exp]

theorem Base.characters_iff (b : Base A S) (z : ι → ℂ) :
    LinearIndependent ℚ (A.mkQ ∘ z) ↔
      ∀ m : ι → ℤ, character m (Complex.exp ∘ z) ∈ Complex.exp '' (A : Set ℂ) → m = 0 := by
  simp only [rows_iff, b.character_iff]

theorem Base.full_rows (b : Base A S) (hF : F ≤ K A) (z a : ι → ℂ)
    (ha : ∀ i, a i ∈ F) (hne : ∀ i, a i ≠ 0)
    (hz : ∀ m : ι → ℤ, row m z ∈ A → m = 0) :
    (Fintype.card ι : Cardinal) ≤ Algebra.trdeg F
      (IntermediateField.adjoin F (range z ∪ range (fun i => a i * Complex.exp (z i)))) :=
  b.full_shift hF z a ha hne ((rows_iff A z).mpr hz)

theorem Base.full_characters (b : Base A S) (hF : F ≤ K A) (z a : ι → ℂ)
    (ha : ∀ i, a i ∈ F) (hne : ∀ i, a i ≠ 0)
    (hz : ∀ m : ι → ℤ, character m (Complex.exp ∘ z) ∈ Complex.exp '' (A : Set ℂ) → m = 0) :
    (Fintype.card ι : Cardinal) ≤ Algebra.trdeg F
      (IntermediateField.adjoin F (range z ∪ range (fun i => a i * Complex.exp (z i)))) :=
  b.full_shift hF z a ha hne ((b.characters_iff z).mpr hz)

end SEAC.Rel
