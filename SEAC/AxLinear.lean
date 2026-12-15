import EAC21.ArcDimension
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# Two ranks of a space of linear relations
-/

noncomputable section
namespace SEAC.Ax
open Set Cardinal Module Submodule
open EAC21.Arc
open scoped Classical

variable {K V W T ι : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup T] [Module K T]

theorem map_rank (f : V →ₗ[K] W) (P : Submodule K V) [FiniteDimensional K P] :
    finrank K (P.map f) + finrank K (P ⊓ LinearMap.ker f : Submodule K V) =
      finrank K P := by
  have h := f.rank_map_add_rank_inf_ker P
  rw [← Module.finrank_eq_rank,← Module.finrank_eq_rank,← Module.finrank_eq_rank] at h
  exact_mod_cast h

theorem rank_comparison [FiniteDimensional K V] (f : V →ₗ[K] W) (g : V →ₗ[K] T)
    (P : Submodule K V) (h : P ≤ LinearMap.ker g) :
    finrank K P + finrank K ((LinearMap.ker f).map g) ≤
      finrank K (LinearMap.ker f) + finrank K (P.map f) := by
  have h₁ := map_rank f P
  have h₂ := map_rank g (LinearMap.ker f)
  have h₃ := Submodule.finrank_mono (show P ⊓ LinearMap.ker f ≤
    LinearMap.ker f ⊓ LinearMap.ker g from le_inf inf_le_right (inf_le_left.trans h))
  omega

variable [Fintype ι]

def lin (K : Type) [Field K] [Module K V] (w : ι → V) : (ι → K) →ₗ[K] V where
  toFun c := ∑ i, c i • w i
  map_add' c d := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' r c := by simp [Finset.smul_sum,mul_smul]

theorem lin_single (w : ι → V) (i : ι) : lin K w (Pi.single i 1) = w i := by
  change ∑ j, (Pi.single i 1 : ι → K) j • w j = w i
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [Pi.single_eq_of_ne h]
  · simp

theorem lin_range (w : ι → V) : LinearMap.range (lin K w) = span K (range w) := by
  ext x
  rw [Submodule.mem_span_range_iff_exists_fun]
  rfl

theorem map_span_range {κ : Type} (f : V →ₗ[K] W) (w : κ → V) :
    (span K (range w)).map f = span K (range (f ∘ w)) := by
  rw [Submodule.map_span,range_comp]

theorem span_columns (w : ι → V) :
    ∃ s : Finset ι, LinearIndependent K (fun i : s => w i) ∧
      (∀ i, ∃ c : s → K, ∑ j : s, c j • w j = w i) ∧
      s.card = finrank K (span K (range w)) := by
  obtain ⟨s,hs,hm,hc⟩ := select_columns (M := K) w
  refine ⟨s,hs,?_,hc⟩
  intro i
  have hi := hm i
  rw [image_eq_range] at hi
  exact (Submodule.mem_span_range_iff_exists_fun K).mp hi

omit [Fintype ι] in
theorem pivot_over {κ : Type} [Fintype κ] (p : κ ↪ ι) (w : κ → ι → K)
    (hp : ∀ j, w j (p j) ≠ 0) (h0 : ∀ j k, j ≠ k → w j (p k) = 0) :
    LinearIndependent K w := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hi := congrFun hc (p i)
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hi
  rw [Finset.sum_eq_single i (fun j _ h => by rw [h0 j i h,mul_zero]) (by simp)] at hi
  exact (mul_eq_zero.mp hi).resolve_right (hp i)

end SEAC.Ax
