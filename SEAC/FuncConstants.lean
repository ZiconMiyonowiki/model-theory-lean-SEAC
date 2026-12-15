import SEAC.FuncUltra

/-! Removing the fixed complex coefficients from an algebraic value.
A fixed nonconstant transcendental stays transcendental even after
adjoining arbitrary sequences of pointwise algebraic elements. -/

open Polynomial
noncomputable section
namespace SEAC.Func

open Filter

def constants (R : Subfield HField) (S : Finset ℂ) : Subfield HField :=
  R ⊔ Subfield.closure (fixC '' (S : Set ℂ))

lemma le_constants (R : Subfield HField) (S : Finset ℂ) : R ≤ constants R S := le_sup_left

lemma fix_mem_constants {R : Subfield HField} {S : Finset ℂ} {t : ℂ} (ht : t ∈ S) :
    fixC t ∈ constants R S :=
  (show Subfield.closure (fixC '' (S : Set ℂ)) ≤ constants R S from le_sup_right)
    (Subfield.subset_closure ⟨t,ht,rfl⟩)

lemma constants_le {R L : Subfield HField} {S : Finset ℂ}
    (hr : R ≤ L) (hs : ∀ t ∈ S, fixC t ∈ L) : constants R S ≤ L := by
  refine sup_le hr (Subfield.closure_le.mpr ?_)
  rintro _ ⟨t,ht,rfl⟩
  exact hs t ht

open scoped Classical in
lemma constants_insert (R : Subfield HField) (S : Finset ℂ) (t : ℂ) :
    constants R (insert t S) ≤ extend (constants R S) (fixC t) := by
  apply constants_le ((le_constants _ _).trans (le_extend _ _))
  intro c hc
  rcases Finset.mem_insert.mp hc with rfl | hc
  · exact mem_extend _ _
  · exact le_extend _ _ (fix_mem_constants hc)

lemma const_algebraic {R : Subfield HField} {S : Finset ℂ} {t : ℂ}
    (ht : t ∈ ac (Subfield.closure (S : Set ℂ))) :
    fixC t ∈ ac (constants R S) := by
  have h : Subfield.closure (S : Set ℂ) ≤ (constants R S).comap fixC :=
    Subfield.closure_le.mpr (fun _ hv => Subfield.mem_comap.mpr (fix_mem_constants hv))
  exact ac_map fixC (fun _ hu => Subfield.mem_comap.mp (h hu)) ht

/-- Fixed constants do not introduce new algebraicity for a pointwise
algebraic number represented by a sequence. -/
lemma eliminate {R : Subfield HField} (hr : ∀ K : Subfield ℂ, R ≤ starField K)
    (S : Finset ℂ) {x : HField} (hq : x ∈ starField (ac prime))
    (hx : x ∈ ac (constants R S)) : x ∈ ac R := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ac_mono (constants_le le_rfl (by simp)) hx
  | @insert t S _ ih =>
    apply ih
    have he := ac_mono (constants_insert R S t) hx
    by_contra hn
    have ht := exchange he hn
    let K := Subfield.closure (S : Set ℂ)
    have hsub : extend (constants R S) x ≤ starField (ac K) := by
      apply extend_le
      · exact constants_le (hr _) (fun _ h => fix_mem_star (le_ac K (Subfield.subset_closure h)))
      · obtain ⟨b,hb⟩ := hq
        exact ⟨fun i => ⟨(b i).1, ac_mono (prime_le K) (b i).2⟩, hb⟩
    have hta : t ∈ ac (ac K) := ac_star_fixed (ac_mono hsub ht)
    rw [ac_ac] at hta
    have ht' : fixC t ∈ ac (constants R S) := const_algebraic hta
    exact hn (ac_le (extend_le (le_ac _) ht') he)

lemma to_slice {R : Subfield HField} {S : Finset ℂ} {K : Subfield ℂ} {t : ℂ}
    (hr : R ≤ starField K) (hs : (S : Set ℂ) ⊆ ac (extend K t)) :
    ac (constants R S) ≤ ac (extend (starField K) (fixC t)) := by
  have hh : extend K t ≤ (extend (starField K) (fixC t)).comap fixC :=
    extend_le (fun _ h => Subfield.mem_comap.mpr (le_extend _ _ (fix_mem_star h)))
      (Subfield.mem_comap.mpr (mem_extend _ _))
  exact ac_le (constants_le ((hr.trans (le_extend _ _)).trans (le_ac _))
    (fun _ h => ac_map fixC (fun _ he => Subfield.mem_comap.mp (hh he)) (hs h)))

end SEAC.Func
