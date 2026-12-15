import SEAC.FlagResidual

/-!
# The two endpoint cases for additive image dimension
-/

noncomputable section
namespace SEAC.Flag
open Set Cardinal
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ]

open IntermediateField

variable {K : Base} {X Y : ι → ℂ} {U V : Lattice ι} {f : Rows κ ι}

def addValues (X : ι → ℂ) (U : Lattice ι) : Set ℂ :=
  rowAdd X '' (U : Set (Row ι))

theorem add_top (K : Base) (X : ι → ℂ) :
    td K (addValues X ⊤) = adim K X := by
  apply le_antisymm
  · apply td_le
    rintro _ ⟨u,_,rfl⟩
    exact rowAdd_mem (X := X) (fun i => subset_adjoin K (range X) (mem_range_self i)) u
  · apply td_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨_,Submodule.mem_top,rowAdd_single X i⟩

theorem Split.add_le (s : Split U V f) {T : Set ℂ} (ht : addValues X U ⊆ T) :
    td K (addValues X V) ≤ td K T + adim (enlarge K T) (projA f X) := by
  unfold adim
  rw [← td_tower]
  let L := adjoin K (T ∪ range (projA f X))
  have hT : T ⊆ L := subset_union_left.trans (subset_adjoin _ _)
  have hX (i : κ) : projA f X i ∈ L :=
    subset_adjoin K (T ∪ range (projA f X)) (Or.inr (mem_range_self i))
  apply td_le
  rintro _ ⟨u,hu,rfl⟩
  rw [← s.join] at hu
  obtain ⟨x,hx,_,⟨y,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hu
  rw [rowAdd_add,← rowAdd_proj]
  exact L.add_mem (hT (ht ⟨x,hx,rfl⟩)) (rowAdd_mem hX y)

theorem full_add_sub (hp : adim K X = Fintype.card ι) (hv : Saturated V) :
    (rank V : Cardinal) ≤ td K (addValues X V) := by
  obtain ⟨k,f,s⟩ := hv.rows le_top
  have h := s.add_le (K := K) (X := X) (T := addValues X V) (Subset.rfl)
  have e := s.rank_eq
  rw [rank_top] at e
  rw [add_top,hp,e,Nat.cast_add] at h
  exact (Cardinal.add_nat_le_add_nat_iff _).mp (h.trans
    (add_le_add le_rfl (td_range_le _ _)))

theorem residual_full (hp : adim K X = Fintype.card ι)
    (ha : Adjacent K X Y U V) (s : Split U V f) :
    adim (enlarge K (values X Y U)) (projA f X) = Fintype.card κ := by
  apply le_antisymm (td_range_le _ _)
  have h := (full_add_sub hp ha.2.1.1).trans
    (s.add_le (K := K) (T := values X Y U) (fun _ hx => .inl hx))
  have he : td K (values X Y U) = rank U := ha.1.2
  rw [s.rank_eq,Nat.cast_add,he] at h
  exact add_cancel_nat h

omit [Fintype κ] in
theorem residual_small (f : Rows κ ι) (hp : adim K X ≤ 2) (T : Set ℂ) :
    adim (enlarge K T) (projA f X) ≤ 2 := by
  apply (td_decrease K T _).trans
  apply le_trans _ hp
  apply td_le
  rintro _ ⟨i,rfl⟩
  exact rowAdd_mem (X := X) (fun j => subset_adjoin K (range X) (mem_range_self j)) _

end SEAC.Flag
