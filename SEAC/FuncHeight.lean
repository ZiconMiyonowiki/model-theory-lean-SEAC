import SEAC.FuncUltra

/-! Polynomially bounded integer sequences form a ring. Its fraction field
contains all rational parameters of the prescribed height. -/

open Polynomial
noncomputable section
namespace SEAC.Func

open Filter

def heightRing (H : ℕ → ℕ) : Subring HField where
  carrier := {x | ∃ D : ℕ, ∃ a : ℕ → ℤ, germ (fun n => (a n : ℂ)) = x ∧
    ∀ᶠ n in hyperfilter ℕ, (a n).natAbs ≤ (H n + 2) ^ D}
  zero_mem' := by
    refine ⟨0, fun _ => 0, ?_, Eventually.of_forall fun _ => by simp⟩
    simp only [Int.cast_zero]
    exact map_zero germ
  one_mem' := by
    refine ⟨0, fun _ => 1, ?_, Eventually.of_forall fun _ => by simp⟩
    simp only [Int.cast_one]
    exact map_one germ
  neg_mem' := by
    rintro _ ⟨D, a, rfl, ha⟩
    refine ⟨D, fun n => -a n, ?_, ?_⟩
    · simp only [Int.cast_neg]
      exact map_neg germ (fun n => (a n : ℂ))
    · simpa using ha
  mul_mem' := by
    rintro _ _ ⟨D, a, rfl, ha⟩ ⟨E, b, rfl, hb⟩
    refine ⟨D+E, fun n => a n * b n, ?_, ?_⟩
    · simp only [Int.cast_mul]
      exact map_mul germ (fun n => (a n : ℂ)) (fun n => (b n : ℂ))
    · filter_upwards [ha,hb] with n hn hm
      rw [Int.natAbs_mul, pow_add]
      exact Nat.mul_le_mul hn hm
  add_mem' := by
    rintro _ _ ⟨D, a, rfl, ha⟩ ⟨E, b, rfl, hb⟩
    refine ⟨max D E + 1, fun n => a n + b n, ?_, ?_⟩
    · simp only [Int.cast_add]
      exact map_add germ (fun n => (a n : ℂ)) (fun n => (b n : ℂ))
    · filter_upwards [ha,hb] with n hn hm
      have hD := hn.trans (Nat.pow_le_pow_right (by omega : 0 < H n + 2) (le_max_left D E))
      have hE := hm.trans (Nat.pow_le_pow_right (by omega : 0 < H n + 2) (le_max_right D E))
      refine ((Int.natAbs_add_le _ _).trans (Nat.add_le_add hD hE)).trans ?_
      rw [← Nat.mul_two, pow_succ]
      exact Nat.mul_le_mul_left _ (by omega)

def heightField (H : ℕ → ℕ) : Subfield HField :=
  Subfield.closure (heightRing H : Set HField)

lemma height_le_star (H : ℕ → ℕ) (K : Subfield ℂ) :
    heightField H ≤ starField K := by
  apply Subfield.closure_le.mpr
  rintro _ ⟨_,a,rfl,_⟩
  exact germ_mem_star.mpr (Eventually.of_forall fun _ => K.intCast_mem _)

lemma int_height {H : ℕ → ℕ} (a : ℕ → ℤ) (h : ∀ n, (a n).natAbs ≤ H n) :
    germ (fun n => (a n : ℂ)) ∈ heightField H := by
  apply Subfield.subset_closure
  exact ⟨1, a, rfl, Eventually.of_forall fun n => (h n).trans (by simp)⟩

lemma rat_height {H : ℕ → ℕ} (q : ℕ → ℚ)
    (hq : ∀ n, (q n).num.natAbs ≤ H n ∧ (q n).den ≤ H n) :
    germ (fun n => (q n : ℂ)) ∈ heightField H := by
  have hh := (heightField H).div_mem
    (int_height (H := H) (fun n => (q n).num) (fun n => (hq n).1))
    (int_height (H := H) (fun n => ((q n).den : ℤ)) (fun n => by simpa using (hq n).2))
  simp only [Rat.cast_def, Int.cast_natCast] at hh ⊢
  exact hh

/-- Clear denominators inside the indicated subring. -/
lemma clear_subring {E : Type} [Field E] {R : Subring E} {x : E}
    (hx : x ∈ ac (Subfield.closure (R : Set E))) : IsAlgebraic R x := by
  let L := Subfield.closure (R : Set E)
  let i := R.subtype.codRestrict L (fun r => Subfield.subset_closure r.2)
  let := i.toAlgebra
  let : IsScalarTower R L E := .of_algebraMap_eq (fun _ => rfl)
  let : FaithfulSMul R L := (faithfulSMul_iff_algebraMap_injective R L).mpr
    (fun _ _ he => Subtype.ext (congrArg (fun z : L => (z : E)) he))
  let : IsFractionRing R L := by
    refine IsFractionRing.of_field _ _ (fun z => ?_)
    have hz := Subfield.mem_closure_iff.mp z.2
    rw [Subring.closure_eq] at hz
    obtain ⟨a,ha,b,hb,he⟩ := hz
    exact ⟨⟨a,ha⟩, ⟨b,hb⟩, Subtype.ext he.symm⟩
  let : Algebra.IsAlgebraic R L := IsLocalization.isAlgebraic _ (nonZeroDivisors R)
  exact (show IsAlgebraic L x from mem_ac.mp hx).restrictScalars R

end SEAC.Func
