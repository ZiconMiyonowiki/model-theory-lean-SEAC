import SEAC.FlagCoordinates
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.Algebra.Module.Projective

/-!
# Complementing a saturated lattice inside a larger lattice
-/

noncomputable section
namespace SEAC.Flag
open Set
open scoped Classical

variable {ι κ : Type} {U V W : Lattice ι}

theorem sat_bot (ι : Type) : Saturated (⊥ : Lattice ι) := by
  intro m hm v hv
  change m • v = 0 at hv
  exact (smul_eq_zero.mp hv).resolve_left hm

theorem sat_top (ι : Type) : Saturated (⊤ : Lattice ι) :=
  fun _ _ _ _ => Submodule.mem_top

theorem Saturated.quotient (hu : Saturated U) :
    Module.IsTorsionFree ℤ (Row ι ⧸ U) := by
  apply Module.isTorsionFree_iff_smul_eq_zero.mpr
  intro m x hx
  obtain ⟨v,rfl⟩ := U.mkQ_surjective x
  by_cases hm : m = 0
  · exact .inl hm
  rw [← map_smul,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at hx
  right
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact hu m hm v hx

variable [Fintype ι]

theorem Saturated.split (hu : Saturated U) (h : U ≤ V) :
    ∃ W : Lattice ι, Disjoint U W ∧ U ⊔ W = V := by
  have := hu.quotient
  obtain ⟨g,hg⟩ := U.mkQ.exists_rightInverse_of_surjective U.range_mkQ
  have he (x) : U.mkQ (g x) = x := LinearMap.congr_fun hg x
  refine ⟨V ⊓ LinearMap.range g,?_,le_antisymm (sup_le h inf_le_left) ?_⟩
  · apply Submodule.disjoint_def.mpr
    rintro _ hx ⟨_,v,rfl⟩
    have e : v = 0 := by
      rw [← he v,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
      exact hx
    rw [e,map_zero]
  · intro x hx
    have ha : x - g (U.mkQ x) ∈ U := by
      rw [← Submodule.Quotient.mk_eq_zero,← Submodule.mkQ_apply,map_sub,he,sub_self]
    have hb : g (U.mkQ x) ∈ V := by
      simpa using V.sub_mem hx (h ha)
    exact Submodule.mem_sup.mpr ⟨_,ha,_,⟨hb,_,rfl⟩,sub_add_cancel _ _⟩

theorem rank_top (ι : Type) [Fintype ι] : rank (⊤ : Lattice ι) = Fintype.card ι := by
  rw [rank,finrank_top,Module.finrank_pi]

omit [Fintype ι] in
theorem rank_bot (ι : Type) : rank (⊥ : Lattice ι) = 0 := by
  rw [rank,finrank_bot]

theorem rank_mono (h : U ≤ V) : rank U ≤ rank V :=
  Submodule.finrank_mono h

theorem rank_sup (h : Disjoint U V) : rank (U ⊔ V) = rank U + rank V := by
  have e := Submodule.rank_sup_add_rank_inf_eq U V
  have hm : Module.rank ℤ (⊥ : Lattice ι) = 0 := by
    rw [← Submodule.finrank_eq_rank,finrank_bot,Nat.cast_zero]
  rw [h.eq_bot,hm,add_zero] at e
  rw [rank,rank,rank,← Nat.cast_inj (R := Cardinal),Nat.cast_add,
    Module.finrank_eq_rank,Module.finrank_eq_rank,Module.finrank_eq_rank]
  exact e

theorem rank_pos (h : U ≠ ⊥) : 0 < rank U := by
  have : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr h
  exact Module.finrank_pos

theorem Saturated.rank_lt (hu : Saturated U) (h : U < V) : rank U < rank V := by
  obtain ⟨W,hd,he⟩ := hu.split h.le
  have hw : W ≠ ⊥ := by
    intro hw
    rw [hw,sup_bot_eq] at he
    exact h.ne he
  rw [← he,rank_sup hd]
  exact Nat.lt_add_of_pos_right (rank_pos hw)

end SEAC.Flag
