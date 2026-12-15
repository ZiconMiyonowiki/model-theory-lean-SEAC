import SEAC.FreshField
import SEAC.FlagFields
import SEAC.AxDegree

/-!
# Extending constants to the complex numbers without loss of rank

An independent subfamily of a given tuple is sent to new variables.
Rank equality for every subconfiguration follows by comparing towers.
-/

noncomputable section
namespace SEAC.Curve
open Set Cardinal IntermediateField
open SEAC.Ax
open scoped Classical

variable {ι : Type} [Fintype ι] {K : Flag.Base}

theorem fresh_degrees (K : Flag.Base) (x : ι → ℂ) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra ℂ F) (f : ℂ →+* F),
      (∀ c ∈ K, f c = algebraMap ℂ F c) ∧
      ∀ S : Set ℂ, S ⊆ adjoin K (range x) →
        deg ℂ (f '' S) = Flag.td K S := by
  obtain ⟨s,i,hi,he⟩ := EAC21.Arc.basis_from_generators K x
  obtain ⟨F,hF,hA,f,hf,hu⟩ := Geo.fresh_embedding hi
  refine ⟨F,hF,hA,f,hf,?_⟩
  let φ : ℂ →ₐ[K] F := { f with commutes' := fun c => hf c c.property }
  let T := φ '' range x
  have hT : deg K T = deg K (range x) := deg_map φ _
  have hle : deg K T ≤ deg ℂ T := by
    let L := adjoin ℂ T
    let u : s → L := fun j => ⟨f (x (i j)),subset_adjoin _ _ ⟨_,mem_range_self (i j),rfl⟩⟩
    have hi' : AlgebraicIndependent ℂ u := AlgebraicIndependent.of_comp L.val hu
    exact (hT.trans he.symm).le.trans hi'.cardinalMk_le_trdeg
  have hd : deg K T = deg ℂ T := le_antisymm hle (deg_anti K ℂ T)
  have hfin : deg K T < ℵ₀ := hT.trans_lt ((deg_range_le K x).trans_lt natCast_lt_aleph0)
  intro S hS
  change deg ℂ (φ '' S) = deg K S
  rw [← deg_map φ S]
  refine le_antisymm (deg_anti K ℂ _) ?_
  have hg : φ '' S ⊆ adjoin K T := by
    rw [show T = φ '' range x from rfl,← adjoin_map]
    rintro _ ⟨a,ha,rfl⟩
    exact ⟨a,hS ha,rfl⟩
  have hh := deg_exchange ℂ hg
  rw [← hd,add_comm (deg K T),add_comm (deg K T)] at hh
  exact (Cardinal.add_le_add_iff_of_lt_aleph0 hfin).mp hh

theorem transcendental_fresh {F : Type} [Field F] [Algebra ℂ F] {f : ℂ →+* F} {x : ℂ}
    (hx : Transcendental K x) (h : deg ℂ (f '' {x}) = Flag.td K {x}) :
    ∀ c : ℂ, f x ≠ algebraMap ℂ F c := by
  intro c hc
  have hh : deg ℂ (f '' {x}) = 0 := by
    rw [image_singleton,hc,deg,trdeg_eq_zero_iff,
      IntermediateField.isAlgebraic_adjoin_iff_isAlgebraic,Set.forall_mem_singleton]
    exact isAlgebraic_algebraMap c
  exact Flag.td_nonzero (mem_singleton x) hx (h.symm.trans hh)

end SEAC.Curve
