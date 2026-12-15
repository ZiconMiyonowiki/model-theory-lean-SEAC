import SEAC.FuncClosure

/-! A finite family of relative one-variable tests for algebraicity.
Only the original coefficient set enters this family. -/

open Polynomial
noncomputable section
namespace SEAC.Func

abbrev Slice := Subfield ℂ × ℂ

def sliceTests (S : Finset ℂ) : Finset Slice := by
  classical
  exact ((S.powerset.image fun (T : Finset ℂ) => Subfield.closure (T : Set ℂ)) ×ˢ S).filter
    (fun a => (S : Set ℂ) ⊆ ac (extend a.1 a.2))

lemma slice_data (S : Finset ℂ) {a : Slice} (ha : a ∈ sliceTests S) :
    (S : Set ℂ) ⊆ ac (extend a.1 a.2) := by
  classical
  exact (Finset.mem_filter.mp ha).2

/-- For an element algebraic over the coefficient field, being algebraic over
the prime field is equivalent to being algebraic on every one-variable slice. -/
lemma slice_criterion (S : Finset ℂ) {x : ℂ} (hx : x ∈ ac (Subfield.closure (S : Set ℂ))) :
    IsAlgebraic ℚ x ↔ ∀ a ∈ sliceTests S, x ∈ ac a.1 := by
  classical
  refine ⟨fun h a _ => ac_mono (prime_le _) (mem_ac_prime.mpr h), fun h => ?_⟩
  by_contra hbad
  let B := S.powerset.filter (fun (T : Finset ℂ) => x ∉ ac (Subfield.closure (T : Set ℂ)))
  have h0 : ∅ ∈ B := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩
    intro h'
    apply hbad
    exact mem_ac_prime.mp (ac_mono (Subfield.closure_le.mpr (by simp)) h')
  obtain ⟨T, hT, hmax⟩ := B.exists_max_image Finset.card ⟨_, h0⟩
  obtain ⟨hsub, hn⟩ := Finset.mem_filter.mp hT
  replace hsub := Finset.mem_powerset.mp hsub
  let K := Subfield.closure (T : Set ℂ)
  have hk : x ∉ ac K := hn
  have maximal : ∀ r ∈ S, r ∉ T → x ∈ ac (extend K r) := by
    intro r hr hrt
    have hnr : insert r T ∉ B := by
      intro hb
      have hh := hmax _ hb
      rw [Finset.card_insert_of_notMem hrt] at hh
      exact Nat.not_succ_le_self _ hh
    have hh : x ∈ ac (Subfield.closure ((insert r T : Finset ℂ) : Set ℂ)) := by
      by_contra no
      exact hnr (Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.insert_subset hr hsub), no⟩)
    refine ac_mono (Subfield.closure_le.mpr ?_) hh
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact mem_extend _ _
    · exact le_extend K _ (Subfield.subset_closure hz)
  obtain ⟨t, ht, hnt⟩ := Finset.not_subset.mp (show ¬S ⊆ T from fun hst =>
    hk (ac_mono (Subfield.closure_mono hst) hx))
  apply hk (h (K,t) ?_)
  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_image.mpr
    ⟨T, Finset.mem_powerset.mpr hsub, rfl⟩, ht⟩, ?_⟩
  intro r hr
  by_cases hrt : r ∈ T
  · exact le_ac _ (le_extend K t (Subfield.subset_closure hrt))
  exact ac_le (extend_le ((le_extend K t).trans (le_ac _)) (maximal t ht hnt))
    (exchange (maximal r hr hrt) hk)

end SEAC.Func
