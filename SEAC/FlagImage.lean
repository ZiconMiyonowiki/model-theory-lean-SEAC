import SEAC.FlagFields
import SEAC.FlagCoordinates

/-!
# Relative degree of an integral projection
-/

noncomputable section
namespace SEAC.Flag
open Set Cardinal
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ]

open IntermediateField

variable {K : Base} {X Y : ι → ℂ} {U V : Lattice ι}

theorem rowAdd_mem {F : Type} [Field F] [Algebra F ℂ] {L : IntermediateField F ℂ}
    (h : ∀ i, X i ∈ L) (u : Row ι) : rowAdd X u ∈ L :=
  L.sum_mem fun i _ => L.mul_mem (L.intCast_mem _) (h i)

theorem rowMul_mem {F : Type} [Field F] [Algebra F ℂ] {L : IntermediateField F ℂ}
    (h : ∀ i, Y i ∈ L) (u : Row ι) : rowMul Y u ∈ L :=
  L.prod_mem fun i _ => L.pow_mem (h i) _

theorem dim_top (K : Base) (X Y : ι → ℂ) :
    dim K X Y ⊤ = td K (range X ∪ range Y) := by
  apply le_antisymm
  · apply td_le
    rintro _ (⟨u,_,rfl⟩|⟨u,_,rfl⟩)
    · exact rowAdd_mem (X := X) (fun i => subset_adjoin K (range X ∪ range Y) (Or.inl (mem_range_self i))) _
    · exact rowMul_mem (Y := Y) (fun i => subset_adjoin K (range X ∪ range Y) (Or.inr (mem_range_self i))) _
  · apply td_mono
    rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact .inl ⟨_,Submodule.mem_top,rowAdd_single X i⟩
    · exact .inr ⟨_,Submodule.mem_top,rowMul_single Y i⟩

theorem dim_bot (K : Base) (X Y : ι → ℂ) : dim K X Y ⊥ = 0 := by
  apply td_eq_zero
  rintro _ (⟨u,hu,rfl⟩|⟨u,hu,rfl⟩)
  · rw [show u = 0 from hu,rowAdd_zero]
    exact isAlgebraic_zero
  · rw [show u = 0 from hu,rowMul_zero]
    exact isAlgebraic_one

theorem values_mono (X Y : ι → ℂ) (h : U ≤ V) :
    values X Y U ⊆ values X Y V :=
  union_subset_union (image_mono h) (image_mono h)

theorem dim_mono (K : Base) (X Y : ι → ℂ) (h : U ≤ V) :
    dim K X Y U ≤ dim K X Y V := td_mono (values_mono X Y h)

theorem dim_sup (K : Base) (X : ι → ℂ) (hy : ∀ i, Y i ≠ 0) (U V : Lattice ι) :
    dim K X Y (U ⊔ V) = td K (values X Y U ∪ values X Y V) := by
  apply le_antisymm
  · let L := adjoin K (values X Y U ∪ values X Y V)
    have hu : values X Y U ⊆ L := subset_union_left.trans (subset_adjoin _ _)
    have hv : values X Y V ⊆ L := subset_union_right.trans (subset_adjoin _ _)
    apply td_le
    rintro _ (⟨u,hu',rfl⟩|⟨u,hu',rfl⟩)
    · obtain ⟨x,hx,y,hy',rfl⟩ := Submodule.mem_sup.mp hu'
      rw [rowAdd_add]
      exact L.add_mem (hu (.inl ⟨_,hx,rfl⟩)) (hv (.inl ⟨_,hy',rfl⟩))
    · obtain ⟨x,hx,y,hy',rfl⟩ := Submodule.mem_sup.mp hu'
      rw [rowMul_add hy]
      exact L.mul_mem (hu (.inr ⟨_,hx,rfl⟩)) (hv (.inr ⟨_,hy',rfl⟩))
  · exact td_mono (union_subset (values_mono X Y le_sup_left) (values_mono X Y le_sup_right))

theorem dim_extend (K : Base) (X : ι → ℂ) (hy : ∀ i, Y i ≠ 0) (U : Lattice ι)
    (f : Rows κ ι) (J : Lattice κ) :
    dim K X Y (U ⊔ J.map f) =
      dim K X Y U + dim (enlarge K (values X Y U)) (projA f X) (projM f Y) J := by
  rw [dim_sup K X hy,values_map f hy,td_tower]
  rfl

theorem dim_range (K : Base) (X : ι → ℂ) (hy : ∀ i, Y i ≠ 0) (f : Rows κ ι) :
    dim K X Y (LinearMap.range f) = td K (range (projA f X) ∪ range (projM f Y)) := by
  rw [← dim_top]
  unfold dim
  rw [values_range f hy]

end SEAC.Flag
