import SEAC.Hyperplane

/-!
# Truncating a configuration to a prescribed rank

Every subset of the generated field can be projected at once. There is no
cardinality condition on the family of such projections.
-/

noncomputable section
namespace SEAC.Geo
open Cardinal IntermediateField

variable {ι : Type} [Fintype ι] {K : Base ℂ} {S T : Set ℂ} {x : ι → ℂ} {c : ℂ}

theorem td_after_cut {n : ℕ} (hd : td K S = (n : Cardinal) + 1)
    (hc : c ∈ extend K S)
    (h : ∀ U : Set ℂ, U ⊆ T → td K U < td K S →
      Transcendental (extend K U) c)
    (ht : T ⊆ extend K S) :
    td (extend K {c}) T = min (td K T) (n : Cardinal) := by
  have h₀ : Transcendental K c := by
    have he : td K ∅ = 0 := td_zero_iff.mpr (by simp)
    have hl : td K ∅ < td K S := by rw [he,hd]; positivity
    have ee : extend K ∅ = K := by rw [extend_def, adjoin_empty, sup_bot_eq]
    have H := h ∅ (Set.empty_subset _) hl
    rwa [ee] at H
  have h₁ := td_single_one h₀
  have h₂ : td K ({c} ∪ S) = td K S := td_supplied (Set.singleton_subset_iff.mpr hc)
  rw [td_union, h₁, hd, add_comm (n : Cardinal)] at h₂
  have h₃ := td_cancel Cardinal.one_lt_aleph0 h₂
  rcases lt_or_ge (td K T) (td K S) with hlt | hge
  · have hh := td_commute K {c} T
    rw [td_single_one (h T (Set.Subset.refl _) hlt), h₁, add_comm (td K T)] at hh
    have hh₁ : td K T ≤ (n : Cardinal) := by
      rw [hd] at hlt
      obtain ⟨m,hm⟩ := Cardinal.lt_aleph0.mp
        (hlt.trans (add_lt_aleph0_iff.mpr ⟨natCast_lt_aleph0,one_lt_aleph0⟩))
      rw [hm] at hlt ⊢
      exact_mod_cast (Nat.le_of_lt_succ (show m < n + 1 by exact_mod_cast hlt))
    rw [min_eq_left hh₁]
    exact td_cancel Cardinal.one_lt_aleph0 hh
  · have hm : (n : Cardinal) ≤ td K T := by rw [hd] at hge; exact le_trans le_self_add hge
    rw [min_eq_right hm, ← h₃]
    apply le_antisymm
    · exact td_le_of_mem (ht.trans (show (extend K S : Set ℂ) ⊆ extend (extend K {c}) S from
        extend_mono (le_extend _ _) (Set.Subset.refl _)))
    have he : td K ({c} ∪ S) ≤ td K ({c} ∪ T) := by
      rw [td_supplied (Set.singleton_subset_iff.mpr hc)]
      exact hge.trans (td_mono Set.subset_union_right)
    rw [td_union, td_union, h₁, add_comm 1, add_comm 1] at he
    exact (Cardinal.add_le_add_iff_of_lt_aleph0 one_lt_aleph0).mp he

set_option maxHeartbeats 600000 in
theorem one_cut (x : ι → ℂ) (hk : Algebra.trdeg ℚ K < ℵ₀) {n : ℕ}
    (hd : td K (Set.range x) = (n : Cardinal) + 1) :
    ∃ L : Base ℂ, K ≤ L ∧ Algebra.trdeg ℚ L < ℵ₀ ∧
      ∀ T : Set ℂ, T ⊆ extend K (Set.range x) →
        td L T = min (td K T) (n : Cardinal) := by
  obtain ⟨l,hl,H⟩ := slopes ι (extend_finite hk (Set.finite_range x))
  let B := extend K (Set.range l)
  have hB : td B (Set.range x) = td K (Set.range x) := td_fresh hl
  have eq (T : Set ℂ) (ht : T ⊆ extend K (Set.range x)) : td B T = td K T :=
    (td_preserved (le_extend K (Set.range l)) ht (td_finite _ (Set.finite_range _)) hB.symm).symm
  refine ⟨extend B {form l x}, (le_extend K _).trans (le_extend B _),
    extend_finite (extend_finite hk (Set.finite_range _)) (Set.finite_singleton _), ?_⟩
  intro T ht
  have hgt : T ⊆ extend B (Set.range x) :=
    fun _ hu => extend_mono (le_extend K _) (Set.Subset.refl _) (ht hu)
  rw [← eq T ht]
  apply td_after_cut (hB.trans hd) (form_mem K l x) _ hgt
  intro U hu hlt hc
  have ht' : U ⊆ extend K (Set.range x) := hu.trans ht
  have hzero : td (extend B U) (Set.range x) = 0 := by
    apply td_zero_iff.mpr
    rintro _ ⟨i,rfl⟩
    obtain ⟨σ,hσ,e₀,e₁,eh⟩ := H i
    exact coordinate_alg hl.injective i σ hσ e₀ e₁ eh ht' hc
  have he := td_supplied (K := B) (T := Set.range x) (hu.trans hgt)
  rw [td_union, hzero, add_zero] at he
  exact hlt.ne he

end SEAC.Geo
