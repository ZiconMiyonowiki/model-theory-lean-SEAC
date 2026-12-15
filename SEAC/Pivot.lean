import SEAC.Relative
import EAC21.ArcDimension

/-!
# Choosing generators modulo the base and the exponential period
-/

noncomputable section
namespace SEAC.Pos
open Set Module

variable {ι κ η : Type} {A : Submodule ℚ ℂ}

def line : Submodule ℚ ℂ := Submodule.span ℚ {Rel.tau}

def dot [Fintype κ] (z : κ → ℂ) (q : κ → ℚ) : ℂ := ∑ i, q i • z i

theorem dot_eq [Fintype κ] (z : κ → ℂ) (q : κ → ℚ) :
    dot z q = ∑ i, z i * (q i : ℂ) := by
  simp only [dot, Rat.smul_def, mul_comm]

theorem dot_mem [Fintype κ] {z : κ → ℂ} (hz : ∀ i, z i ∈ A) (q : κ → ℚ) :
    dot z q ∈ A := A.sum_mem fun i _ => A.smul_mem _ (hz i)

theorem mod_dot [Fintype κ] (A : Submodule ℚ ℂ) (z : κ → ℂ) {u : ℂ} :
    A.mkQ u ∈ Submodule.span ℚ (range (A.mkQ ∘ z)) ↔
      ∃ q : κ → ℚ, u - dot z q ∈ A := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  have h (q : κ → ℚ) :
      (∑ i, q i • (A.mkQ ∘ z) i) = A.mkQ u ↔ u - dot z q ∈ A := by
    rw [← Submodule.Quotient.mk_eq_zero,← Submodule.mkQ_apply,map_sub,sub_eq_zero]
    simp only [dot,map_sum,map_smul,Function.comp_apply,eq_comm]
  exact exists_congr h

theorem pivots [Fintype ι] (A : Submodule ℚ ℂ) (z : ι → ℂ) :
    ∃ s : Finset ι, LinearIndependent ℚ (fun i : s => A.mkQ (z i)) ∧
      ∀ u ∈ Submodule.span ℚ (range z), ∃ q : s → ℚ, u - dot (fun i : s => z i) q ∈ A := by
  obtain ⟨s,hi,hg,_⟩ := EAC21.Arc.select_columns (M := ℚ) (A.mkQ ∘ z)
  refine ⟨s,hi,fun u hu => ?_⟩
  rw [← mod_dot]
  have he : range (A.mkQ ∘ (fun i : s => z i)) = (A.mkQ ∘ z) '' (s : Set ι) :=
    (Set.image_eq_range (A.mkQ ∘ z) (s : Set ι)).symm
  rw [he]
  have ht : Submodule.map A.mkQ (Submodule.span ℚ (range z)) ≤
      Submodule.span ℚ ((A.mkQ ∘ z) '' (s : Set ι)) := by
    rw [Submodule.map_span,← Set.range_comp,Submodule.span_le]
    exact Set.range_subset_iff.mpr hg
  exact ht ⟨u,hu,rfl⟩

structure Parameters (A : Submodule ℚ ℂ) (a : η → ℂ) [Fintype η] : Prop where
  mem : ∀ i, a i ∈ A
  period : Rel.tau ∈ A
  ind : LinearIndependent ℚ (line.mkQ ∘ a)
  express : ∀ u ∈ A, ∃ q : η → ℚ, ∃ r : ℚ, u = dot a q + r • Rel.tau

theorem parameters (h : GoodSpace A) :
    ∃ (η : Type) (_ : Fintype η) (a : η → ℂ), Parameters A a := by
  classical
  let _ := h.1
  let b := finBasis ℚ A
  let z := fun i => (b i : ℂ)
  obtain ⟨s,hi,hg⟩ := pivots line z
  have he : Submodule.span ℚ (range z) = A := by
    change Submodule.span ℚ (range (A.subtype ∘ b)) = A
    rw [Set.range_comp,← Submodule.map_span,b.span_eq,Submodule.map_subtype_top]
  refine ⟨s,inferInstance,fun i => z i,fun i => (b i).property,h.2,hi,fun u hu => ?_⟩
  obtain ⟨q,hq⟩ := hg u (by rwa [he])
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp hq
  exact ⟨q,r,by rw [hr,add_sub_cancel]⟩

end SEAC.Pos
