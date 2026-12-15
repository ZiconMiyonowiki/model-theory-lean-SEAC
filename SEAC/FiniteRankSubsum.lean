import SEAC.FiniteRankSources
import SEAC.Candidates
import SEAC.FlagDefs

/-!
# Minimal vanishing subsums and a common principal open
-/

noncomputable section
namespace SEAC.FiniteRank
open MvPolynomial Geo
open scoped Classical

variable {s ι : Type} {K : Flag.Base} {x y : ι → ℂ}

def MinimalSum (f : s → ℂ) (S : Finset s) : Prop :=
  S.Nonempty ∧ ∑ i ∈ S, f i = 0 ∧ ∀ T ⊂ S, T.Nonempty → ∑ i ∈ T, f i ≠ 0

theorem first_minimal {f : s → ℂ} {S : Finset s} (hs : S.Nonempty)
    (h : ∑ i ∈ S, f i = 0) : ∃ T ⊆ S, MinimalSum f T := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hn : ∀ T ⊂ S, T.Nonempty → ∑ i ∈ T, f i ≠ 0
    · exact ⟨S,Finset.Subset.refl _,hs,h,hn⟩
    push Not at hn
    obtain ⟨T,ht,hne,hz⟩ := hn
    obtain ⟨U,hu,he⟩ := ih T ht hne hz
    exact ⟨U,hu.trans ht.1,he⟩

theorem sum_transfer {f g : s → ℂ} {S : Finset s} (h : ∑ i ∈ S, f i = 0)
    (ht : ∀ T ⊆ S, MinimalSum f T → ∑ i ∈ T, g i = 0) : ∑ i ∈ S, g i = 0 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hs
    · simp
    obtain ⟨T,hts,hm⟩ := first_minimal hs h
    have h' := Finset.sdiff_ssubset hts hm.1
    have hf : ∑ i ∈ S \ T, f i = 0 := by
      simpa only [hm.2.1,h,add_zero] using Finset.sum_sdiff hts (f := f)
    rw [← Finset.sum_sdiff hts,ht T hts hm,add_zero]
    exact ih _ h' hf (fun U hu => ht U (hu.trans h'.1))

theorem MinimalSum.nondeg {S : Finset s} {f : s → ℂ} (h : MinimalSum f S) :
    Nondeg (fun i : S => f i) := by
  refine ⟨?_,fun U hu hne => ?_⟩
  · exact (Finset.sum_attach S f).trans h.2.1
  let e := Function.Embedding.subtype (fun i => i ∈ S)
  have hsub : U.map e ⊆ S := by
    intro i hi
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hi
    exact a.property
  have hlt : U.map e ⊂ S := by
    refine ⟨hsub,fun hs => ?_⟩
    have hc := Finset.card_le_card hs
    have hk := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hne)
    rw [Finset.card_map] at hc
    rw [Finset.card_univ,Fintype.card_coe] at hk
    exact (not_le.mpr hk) hc
  have ht := h.2.2 _ hlt hu.map
  rwa [Finset.sum_map] at ht

def OpenAt (x y : ι → ℂ) (P : Eqn K ι) : Prop :=
  aeval (Sum.elim x y) P ≠ 0

theorem nondeg_open [Fintype s] (f : s → Eqn K ι)
    (h : Nondeg (fun i => aeval (Sum.elim x y) (f i))) :
    ∃ P : Eqn K ι, OpenAt x y P ∧ ∀ z w, models K x y z w → OpenAt z w P →
      Nondeg (fun i => aeval (Sum.elim z w) (f i)) := by
  let F := Finset.univ.filter (fun U : Finset s => U.Nonempty ∧ U ≠ Finset.univ)
  refine ⟨∏ U ∈ F, ∑ i ∈ U, f i,?_,fun z w hm ho => ⟨?_,?_⟩⟩
  · rw [OpenAt,map_prod,Finset.prod_ne_zero_iff]
    intro U hu
    obtain ⟨_,hne,hpr⟩ := Finset.mem_filter.mp hu
    rw [map_sum]
    exact h.2 _ hne hpr
  · rw [← map_sum]
    exact hm _ (by rw [map_sum]; exact h.1)
  · intro U hu hp
    rw [OpenAt,map_prod,Finset.prod_ne_zero_iff] at ho
    rw [← map_sum]
    exact ho U (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu,hp⟩)

theorem open_all [Fintype s] (P : s → Eqn K ι) (h : ∀ i, OpenAt x y (P i)) :
    OpenAt x y (∏ i, P i) := by
  rw [OpenAt,map_prod]
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => h i)

theorem open_each [Fintype s] {P : s → Eqn K ι} (h : OpenAt x y (∏ i, P i)) (i : s) :
    OpenAt x y (P i) := by
  rw [OpenAt,map_prod,Finset.prod_ne_zero_iff] at h
  exact h i (Finset.mem_univ _)

end SEAC.FiniteRank
