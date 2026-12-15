import SEAC.Flag
import SEAC.RankLaws
import SEAC.Candidates

/-!
# A nontrivial translation orbit is transcendental

An automorphism acting as a translation by a nonzero rational number
has an infinite forward orbit. This precludes algebraicity over any
intermediate field it fixes pointwise.
-/

noncomputable section
namespace SEAC.Geo
open Set IntermediateField

theorem fixes_extend {K : Base ℂ} {S : Set ℂ} {σ : ℂ ≃+* ℂ}
    (hσ : Flag.Fixes σ K) (h : ∀ u ∈ S, σ u = u) : Flag.Fixes σ (extend K S) := by
  intro z hz
  change z ∈ adjoin K S at hz
  induction hz using IntermediateField.adjoin_induction with
  | mem z hz => exact h z hz
  | algebraMap a => exact hσ _ a.property
  | add a b _ _ ha hb => rw [map_add,ha,hb]
  | inv a _ ha => rw [map_inv₀,ha]
  | mul a b _ _ ha hb => rw [map_mul,ha,hb]

theorem translate_transcendental {K : Base ℂ} {σ : ℂ ≃+* ℂ} (hσ : Flag.Fixes σ K)
    {u : ℂ} {r : ℚ} (hr : r ≠ 0) (ht : σ u = u + r) : Transcendental K u := by
  classical
  rintro ⟨p,hp,h⟩
  let f := fun n : ℕ => u + (n : ℂ) * r
  have hi : Function.Injective f := by
    intro m n he
    have h' := mul_right_cancel₀ (show (r : ℂ) ≠ 0 by exact_mod_cast hr)
      (add_left_cancel (show u + (m : ℂ) * r = u + (n : ℂ) * r from he))
    exact_mod_cast h'
  have hf (n : ℕ) : Polynomial.aeval (f n) p = 0 := by
    induction n with
    | zero => simpa [f]
    | succ n ih =>
      have he : f (n+1) = hσ.asAlg (f n) := by
        change f (n+1) = σ (f n)
        simp [f,ht]
        ring
      rw [he,Polynomial.aeval_algHom_apply,ih,map_zero]
  apply (Set.infinite_range_of_injective hi)
  exact (p.aroots ℂ).toFinset.finite_toSet.subset
    (range_subset_iff.mpr fun n => Multiset.mem_toFinset.mpr (Polynomial.mem_aroots.mpr ⟨hp,hf n⟩))

variable {ι : Type} {K : Base ℂ} {x y : ι → ℂ}

theorem td_add_constants (K : Base ℂ) (x y : ι → ℂ) (v : ι → ℚ) :
    Flag.td K (range (fun i => x i + (v i : ℂ)) ∪ range y) =
      Flag.td K (range x ∪ range y) := by
  have hr (S : Set ℂ) (r : ℚ) : (r : ℂ) ∈ adjoin K S := by
    rw [← map_ratCast (algebraMap K ℂ)]
    exact (adjoin K S).algebraMap_mem _
  apply le_antisymm <;> apply Flag.td_le
  · rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact add_mem (subset_adjoin _ _ (Or.inl (mem_range_self i)))
        (hr _ (v i))
    · exact subset_adjoin _ _ (Or.inr (mem_range_self i))
  · rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
    · have h := subset_adjoin K (range (fun i => x i + (v i : ℂ)) ∪ range y)
        (Or.inl (mem_range_self i))
      simpa using sub_mem h (hr _ (v i))
    · exact subset_adjoin _ _ (Or.inr (mem_range_self i))

end SEAC.Geo
