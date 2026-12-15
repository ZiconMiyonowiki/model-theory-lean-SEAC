import SEAC.FuncInput
import SEAC.FuncOutputs
import SEAC.FuncSliceLift
import SEAC.FuncKernel

/-! Simultaneous selection of the integer relation module and the equations
for the corresponding algebraic values along an arbitrary sequence. -/

open Polynomial
noncomputable section
namespace SEAC.Func

open Filter

variable {ι κ : Type} [Fintype ι]

lemma germ_mon_mem {y : ℕ → ι → ℂ} {R : Subfield HField}
    (hy : ∀ i, germ (fun n => y n i) ∈ R) (m : ι → ℤ) :
    germ (fun n => mon (y n) m) ∈ R := by
  have he : (fun n => mon (y n) m) = ∏ i, (fun n => y n i) ^ m i := by
    funext n
    simp [mon]
  rw [he, map_prod]
  exact prod_mem fun i _ => R.zpow_mem (hy i) _

lemma lift_tests {R : Subfield HField} {S : Finset ℂ} {y : ℕ → ι → ℂ}
    (hr : ∀ K, R ≤ starField K)
    (hy : ∀ i, germ (fun n => y n i) ∈ ac (constants R S)) :
    ∃ D, ∀ᶠ n in hyperfilter ℕ,
      ∀ a ∈ sliceTests S, ∀ i, SliceEq a.1 a.2 (y n i) D := by
  classical
  have ht (ai : ↥(sliceTests S) × ι) :
      ∃ D, ∀ᶠ n in hyperfilter ℕ, SliceEq ai.1.val.1 ai.1.val.2 (y n ai.2) D :=
    slice_lift (to_slice (hr _) (slice_data S ai.1.property) (hy ai.2))
  choose D hD using ht
  refine ⟨Finset.univ.sup D, ?_⟩
  filter_upwards [eventually_all.mpr hD] with n hn
  intro a ha i
  let ai : ↥(sliceTests S) × ι := (⟨a, ha⟩, i)
  exact (hn ai).mono (Finset.le_sup (f := D) (Finset.mem_univ ai))

/-- The relation module can be fixed on an ultrafilter-large set of indices.
The conclusion quantifies over all integral rows *after* the index. -/
lemma lift_tables (split : ∀ p : ℂ[X], p.Splits)
    {R : Subfield HField} {S : Finset ℂ} {y : ℕ → ι → ℂ}
    (hr : ∀ K, R ≤ starField K) (hnz : ∀ n i, y n i ≠ 0)
    (hy : ∀ i, germ (fun n => y n i) ∈ ac (constants R S)) :
    ∃ D, ∃ B ∈ tables ι D, ∀ᶠ n in hyperfilter ℕ,
      ∀ m, IsAlgebraic ℚ (mon (y n) m) ↔ m ∈ Submodule.span ℤ (B : Set (ι → ℤ)) := by
  have hl : constants R S ≤ starField (Subfield.closure (S : Set ℂ)) :=
    constants_le (hr _) (fun _ h => fix_mem_star (Subfield.subset_closure h))
  have hb (i) : ∀ᶠ n in hyperfilter ℕ, y n i ∈ ac (Subfield.closure (S : Set ℂ)) :=
    ac_star (ac_mono hl (hy i))
  obtain ⟨D,hD⟩ := lift_tests hr hy
  refine ⟨D, (Ultrafilter.eventually_exists_mem_iff (tables ι D).finite_toSet).mp ?_⟩
  filter_upwards [hD, eventually_all.mpr hb] with n hn hh
  exact tables_of_slices split (hnz n) hh hn

lemma lift_control {H : ℕ → ℕ} {S : Finset ℂ} {y : ℕ → ι → ℂ}
    (hy : ∀ i, germ (fun n => y n i) ∈ ac (constants (heightField H) S)) (m : ι → ℤ)
    (hm : ∀ᶠ n in hyperfilter ℕ, IsAlgebraic ℚ (mon (y n) m)) :
    ∃ D, ∀ᶠ n in hyperfilter ℕ, Controlled (H n) D (mon (y n) m) := by
  have hx := germ_mon_mem hy m
  have hb := germ_mem_star.mpr (hm.mono (fun _ h => mem_ac_prime.mpr h))
  exact descend (eliminate (height_le_star H) S hb hx)

lemma lift_uniform (split : ∀ p : ℂ[X], p.Splits) (P : Family κ)
    {H : ℕ → ℕ} {q : ℕ → κ → ℚ} {y : ℕ → ι → ℂ}
    (hq : ∀ n, HeightLE (q n) (H n)) (hnz : ∀ n i, y n i ≠ 0)
    (hy : ∀ n i, IsRootIn P (q n) (y n i)) :
    ∃ D, ∃ B ∈ tables ι D, ∃ E, ∀ᶠ n in hyperfilter ℕ,
      (∀ m, IsAlgebraic ℚ (mon (y n) m) ↔ m ∈ Submodule.span ℤ (B : Set (ι → ℤ))) ∧
      ∀ b ∈ B, Controlled (H n) E (mon (y n) b) := by
  classical
  have ha (i) := germ_root hq (x := fun n => y n i) (fun n => hy n i)
  obtain ⟨D,B,hB,hb⟩ := lift_tables split (height_le_star H) hnz ha
  have hh (b : ↥B) :
      ∃ E, ∀ᶠ n in hyperfilter ℕ, Controlled (H n) E (mon (y n) b.val) :=
    lift_control ha b.val (hb.mono fun _ he => (he b.val).mpr (Submodule.subset_span b.property))
  choose E hE using hh
  refine ⟨D, B, hB, Finset.univ.sup E, ?_⟩
  filter_upwards [hb, eventually_all.mpr hE] with n hn hh'
  exact ⟨hn, fun b hb' => (hh' ⟨b,hb'⟩).mono
    (Finset.le_sup (f := E) (Finset.mem_univ (⟨b,hb'⟩ : ↥B)))⟩

end SEAC.Func
