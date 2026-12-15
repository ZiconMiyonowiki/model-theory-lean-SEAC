import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.Basic.Complex.Basic
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

/-! Relative algebraic closure as a subfield, with exchange in the ambient field. -/

open Polynomial
noncomputable section
namespace SEAC.Func

variable {E F : Type} [Field E] [Field F]

/-- Elements of the ambient field algebraic over the indicated subfield. -/
def ac (K : Subfield E) : Subfield E := (algebraicClosure K E).toSubfield

lemma mem_ac {K : Subfield E} {x : E} : x ∈ ac K ↔ IsAlgebraic K x :=
  mem_algebraicClosure_iff

lemma le_ac (K : Subfield E) : K ≤ ac K := by
  intro x hx
  exact (algebraicClosure K E).algebraMap_mem ⟨x, hx⟩

lemma ac_map (f : E →+* F) {K : Subfield E} {L : Subfield F}
    (h : ∀ x ∈ K, f x ∈ L) {x : E} (hx : x ∈ ac K) : f x ∈ ac L := by
  obtain ⟨p, hp, he⟩ := mem_ac.mp hx
  let g := (f.comp K.subtype).codRestrict L (fun z => h z.1 z.2)
  refine mem_ac.mpr ⟨p.map g, ?_, ?_⟩
  · exact fun h0 => hp (Polynomial.map_injective g g.injective (h0.trans (Polynomial.map_zero g).symm))
  · rw [aeval_def, eval₂_eq_eval_map, map_map,
        show (algebraMap L F).comp g = f.comp (algebraMap K E) from rfl,
        ← map_map, eval_map_apply, eval_map, ← aeval_def, he, map_zero]

lemma ac_mono {K L : Subfield E} (h : K ≤ L) : ac K ≤ ac L :=
  fun _ hx => ac_map (RingHom.id E) (fun _ hk => h hk) hx

lemma ac_ac (K : Subfield E) : ac (ac K) = ac K := by
  refine le_antisymm (fun x hx => mem_ac.mpr ?_) (le_ac _)
  exact (show IsAlgebraic (algebraicClosure K E) x from mem_ac.mp hx).restrictScalars K

lemma ac_le {K L : Subfield E} (h : K ≤ ac L) : ac K ≤ ac L :=
  (ac_mono h).trans (ac_ac L).le

/-- Adjoin one ambient element. -/
def extend (K : Subfield E) (t : E) : Subfield E :=
  (IntermediateField.adjoin K {t}).toSubfield

lemma le_extend (K : Subfield E) (t : E) : K ≤ extend K t :=
  IntermediateField.adjoin_contains_field_as_subfield _ _

lemma mem_extend (K : Subfield E) (t : E) : t ∈ extend K t :=
  IntermediateField.subset_adjoin K _ (Set.mem_singleton t)

lemma extend_le {K L : Subfield E} {t : E} (h : K ≤ L) (ht : t ∈ L) :
    extend K t ≤ L := by
  apply IntermediateField.adjoin_le_subfield
  · rintro _ ⟨z, rfl⟩
    exact h z.2
  · exact Set.singleton_subset_iff.mpr ht

lemma matroid_ac (K : Subfield E) (s : Set E) :
    (AlgebraicIndependent.matroid K E).closure s =
      (ac (IntermediateField.adjoin K s).toSubfield : Set E) := by
  rw [AlgebraicIndependent.matroid_closure_eq]
  ext x
  change IsAlgebraic (Algebra.adjoin K s) x ↔ x ∈ ac _
  rw [mem_ac]
  exact (IntermediateField.isAlgebraic_adjoin_iff (F := K) (E := E) (s := s)).symm

lemma matroid_ac_empty (K : Subfield E) :
    (AlgebraicIndependent.matroid K E).closure ∅ = (ac K : Set E) := by
  rw [matroid_ac]
  suffices (IntermediateField.adjoin K (∅ : Set E)).toSubfield = K by rw [this]
  refine le_antisymm (IntermediateField.adjoin_le_subfield K ∅ ?_ (Set.empty_subset _))
    (IntermediateField.adjoin_contains_field_as_subfield _ _)
  rintro _ ⟨x, rfl⟩
  exact x.2

/-- Exchange of one transcendental generator. -/
lemma exchange {K : Subfield E} {x t : E} (hx : x ∈ ac (extend K t)) (hn : x ∉ ac K) :
    t ∈ ac (extend K x) := by
  have he : x ∈ (AlgebraicIndependent.matroid K E).closure (insert t ∅) \
      (AlgebraicIndependent.matroid K E).closure ∅ := by
    rw [matroid_ac_empty, matroid_ac, show insert t (∅ : Set E) = {t} by ext; simp]
    exact ⟨hx, hn⟩
  have hh := (Matroid.closure_exchange he).1
  rw [matroid_ac, show insert x (∅ : Set E) = {x} by ext; simp] at hh
  exact hh

/-- The prime subfield of the complex numbers. -/
def prime : Subfield ℂ := (⊥ : IntermediateField ℚ ℂ).toSubfield

lemma prime_le (K : Subfield ℂ) : prime ≤ K := by
  intro z hz
  obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.mp hz
  simp

lemma mem_ac_prime {z : ℂ} : z ∈ ac prime ↔ IsAlgebraic ℚ z := by
  rw [mem_ac]
  change IsAlgebraic (⊥ : IntermediateField ℚ ℂ) z ↔ _
  exact ⟨fun h => h.restrictScalars ℚ, fun h => h.tower_top _⟩

end SEAC.Func
