import SEAC.FlagLattice

/-!
# Embedding an integral row block next to the previous lattice
-/

noncomputable section
namespace SEAC.Flag
open Set
open scoped Classical

variable {ι κ : Type} {U V : Lattice ι} {f : Rows κ ι}

structure Split (U V : Lattice ι) (f : Rows κ ι) : Prop where
  inj : Function.Injective f
  disj : Disjoint U (LinearMap.range f)
  join : U ⊔ LinearMap.range f = V

theorem Split.lift_le (s : Split U V f) (J : Lattice κ) : U ⊔ J.map f ≤ V :=
  (sup_le_sup_left LinearMap.map_le_range _).trans s.join.le

theorem Split.mem_lift (s : Split U V f) (J : Lattice κ) (x : Row κ) :
    f x ∈ U ⊔ J.map f ↔ x ∈ J := by
  refine ⟨fun hx => ?_,fun hx => (show J.map f ≤ U ⊔ J.map f from le_sup_right)
    (show f x ∈ J.map f from ⟨x,hx,rfl⟩)⟩
  obtain ⟨u,hu,_,⟨y,hy,rfl⟩,he⟩ := Submodule.mem_sup.mp hx
  have hur : u ∈ LinearMap.range f := ⟨x-y,by rw [map_sub,← he,add_sub_cancel_right]⟩
  have h0 := Submodule.disjoint_def.mp s.disj u hu hur
  rw [h0,zero_add] at he
  exact s.inj he ▸ hy

theorem Split.saturated (s : Split U V f) (hv : Saturated V) {J : Lattice κ}
    (hj : Saturated J) : Saturated (U ⊔ J.map f) := by
  intro m hm x hx
  have h := hv m hm x (s.lift_le J hx)
  rw [← s.join] at h
  obtain ⟨u,hu,_,⟨y,rfl⟩,rfl⟩ := Submodule.mem_sup.mp h
  let W := U ⊔ J.map f
  have huw : u ∈ W := (show U ≤ W from le_sup_left) hu
  have h' : f (m • y) ∈ W := by
    rw [map_smul]
    rw [smul_add] at hx
    exact (W.add_mem_iff_right (W.smul_mem m huw)).mp hx
  exact W.add_mem huw ((s.mem_lift J y).mpr (hj m hm _ ((s.mem_lift J _).mp h')))

variable [Fintype ι] [Fintype κ]

theorem basis_rows (U : Lattice ι) :
    ∃ g : Rows (Fin (rank U)) ι, Function.Injective g ∧ LinearMap.range g = U := by
  let e : U ≃ₗ[ℤ] (Row (Fin (rank U))) := (Module.finBasis ℤ U).equivFun
  refine ⟨U.subtype.comp e.symm.toLinearMap,
    U.subtype_injective.comp e.symm.injective,?_⟩
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact (e.symm y).property
  · intro hx
    exact ⟨e ⟨x,hx⟩,by simp⟩

theorem Saturated.rows (hu : Saturated U) (h : U ≤ V) :
    ∃ k : ℕ, ∃ g : Rows (Fin k) ι, Split U V g := by
  obtain ⟨W,hd,he⟩ := hu.split h
  obtain ⟨g,hg,hg'⟩ := basis_rows W
  exact ⟨_,g,hg,by rw [hg']; exact hd,by rw [hg']; exact he⟩

omit [Fintype ι] [Fintype κ] in
theorem rank_map (hi : Function.Injective f) (J : Lattice κ) :
    rank (J.map f) = rank J := by
  exact (Submodule.equivMapOfInjective f hi J).finrank_eq.symm

omit [Fintype κ] in
theorem Split.rank_lift (s : Split U V f) (J : Lattice κ) :
    rank (U ⊔ J.map f) = rank U + rank J := by
  rw [rank_sup (s.disj.mono_right LinearMap.map_le_range),rank_map s.inj]

theorem Split.rank_eq (s : Split U V f) : rank V = rank U + Fintype.card κ := by
  simpa only [Submodule.map_top,s.join,rank_top] using s.rank_lift ⊤

end SEAC.Flag
