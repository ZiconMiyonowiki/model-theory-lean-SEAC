import SEAC.FlagEnlarge
import Mathlib.FieldTheory.AlgebraicClosure

/-!
# Relative Schanuel bounds over algebraic closures
-/

noncomputable section
namespace SEAC.Flag
open Set Cardinal IntermediateField
open scoped Classical

variable {K L : Base} {A : Submodule ℚ ℂ}

def close (K : Base) : Base := (algebraicClosure K ℂ).restrictScalars ℚ

theorem le_close (K : Base) : K ≤ close K := fun x hx =>
  (algebraicClosure K ℂ).algebraMap_mem (⟨x,hx⟩ : K)

theorem close_isAlgClosed (K : Base) : IsAlgClosed (close K) :=
  (IsAlgClosed.algebraicClosure_eq_bot_iff (algebraicClosure K ℂ) ℂ).mp
    (algebraicClosure.algebraicClosure_eq_bot K ℂ)

theorem FiniteBase.close (hK : FiniteBase K) : FiniteBase (SEAC.Flag.close K) := by
  change Algebra.trdeg ℚ (algebraicClosure K ℂ) < ℵ₀
  rw [← trdeg_add_eq ℚ K,
    trdeg_eq_zero_iff.mpr (inferInstance : Algebra.IsAlgebraic K (algebraicClosure K ℂ)),add_zero]
  exact hK

theorem enlarge_base (hKL : K ≤ L) : enlarge K (L : Set ℂ) = L := by
  rw [enlarge,restrictScalars_adjoin_eq_sup]
  exact le_antisymm (sup_le hKL (adjoin_le_iff.mpr Subset.rfl))
    (le_trans (show L ≤ adjoin ℚ (L : Set ℂ) from subset_adjoin _ _) le_sup_right)

theorem td_algebraic (hKL : K ≤ L) (hL : ∀ x ∈ L, IsAlgebraic K x) (S : Set ℂ) :
    td L S = td K S := by
  have he : td K ((L : Set ℂ) ∪ S) = td L S := by
    rw [td_tower,td_eq_zero hL,zero_add,enlarge_base hKL]
  rw [← he]
  refine le_antisymm (td_le_alg ?_) (td_mono subset_union_right)
  rintro z (hz|hz)
  · exact (hL z hz).tower_top _
  · exact alg_mem (subset_adjoin K S hz)

theorem td_close (K : Base) (S : Set ℂ) : td (close K) S = td K S :=
  td_algebraic (le_close _) (fun _ hx => mem_algebraicClosure_iff.mp hx) S

theorem RelativeSC.close (sc : RelativeSC K A) : RelativeSC (SEAC.Flag.close K) A := by
  refine ⟨fun x hx => ⟨le_close _ (sc.1 x hx).1,le_close _ (sc.1 x hx).2⟩,?_⟩
  intro ι inst z hi
  rw [td_close]
  exact sc.2 z hi

theorem RelativeSC.mem_iff (sc : RelativeSC K A) (x : ℂ) :
    x ∈ A ↔ x ∈ K ∧ Complex.exp x ∈ K := by
  refine ⟨sc.1 x,?_⟩
  rintro ⟨hx,hy⟩
  by_contra hn
  let z : Unit → ℂ := fun _ => x
  have hi : LinearIndependent ℚ (A.mkQ ∘ z) := by
    rw [Fintype.linearIndependent_iff]
    intro m hm i
    have he : m () • A.mkQ x = 0 := by simpa only [Fintype.sum_unique,Function.comp_apply,z] using hm
    have hne : A.mkQ x ≠ 0 := by
      rw [Submodule.mkQ_apply,Ne,Submodule.Quotient.mk_eq_zero]
      exact hn
    exact (smul_eq_zero.mp he).resolve_right hne
  have h := sc.2 z hi
  have he : td K (range z ∪ range (Complex.exp ∘ z)) = 0 := by
    apply td_eq_zero
    rintro _ (⟨_,rfl⟩|⟨_,rfl⟩)
    · exact alg_mem hx
    · exact alg_mem hy
  rw [he,Fintype.card_unit,Nat.cast_one] at h
  exact one_ne_zero (le_zero_iff.mp h)

end SEAC.Flag
