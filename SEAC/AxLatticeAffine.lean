import SEAC.AxLattice
import SEAC.AxAffine

/-!
# Algebraic independence on the free coordinates of a large fiber
-/

noncomputable section
namespace SEAC.Ax
open Set Cardinal EAC21.Arc SEAC.Flag
open scoped Classical

variable {ι : Type} [Fintype ι] {K : Base} {x y z v : ι → ℂ}
    {U : Flag.Lattice ι} {s : Finset ι}

theorem rational_rows {V : Submodule ℚ ℂ}
    (hr : ∀ m ∈ U, rowAdd x m ∈ V) {q : ι → ℚ} (hq : q ∈ rational U) :
    lin ℚ x q ∈ V := by
  obtain ⟨d,hd,m,hm,e⟩ := rational_denominator hq
  apply (V.smul_mem_iff (show (d : ℚ) ≠ 0 by exact_mod_cast hd)).mp
  rw [← map_smul,Int.cast_smul_eq_zsmul,e]
  change ∑ i, (m i : ℚ) • x i ∈ V
  simp only [Int.cast_smul_eq_zsmul,zsmul_eq_mul]
  exact hr _ hm

theorem lattice_coordinates (hp : Pivots U s)
    (hr : ∀ m ∈ U, rowAdd z m ∈ K) :
    ∃ (k : ι → K) (c : ι → s → ℚ),
      (∀ i, z i = k i + ∑ j : s, c i j • z j) ∧
      ∀ v : ι → ℂ, (∀ m ∈ U, rowAdd v m = 0) → ∀ i, v i = ∑ j : s, c i j • v j := by
  choose c hc using hp.2.2
  let r (i : ι) := Pi.single i (1 : ℚ) - ∑ j : s, c i j • Pi.single j.val (1 : ℚ)
  have h (i : ι) (x : ι → ℂ) : lin ℚ x (r i) = x i - ∑ j : s, c i j • x j := by
    simp only [r,map_sub,map_sum,map_smul,lin_single]
  have hk (i : ι) : lin ℚ z (r i) ∈ K :=
    rational_rows (V := K.toSubalgebra.toSubmodule) hr (hc i)
  refine ⟨fun i => ⟨_,hk i⟩,c,fun i => ?_,fun v hv i => ?_⟩
  · change z i = lin ℚ z (r i) + _
    rw [h,sub_add_cancel]
  · have he : lin ℚ v (r i) = 0 := rational_rows (V := ⊥) (x := v) hv (hc i)
    exact sub_eq_zero.mp ((h i v).symm.trans he)

theorem lattice_independent (hp : Pivots U s) (hr : ∀ m ∈ U, rowAdd z m ∈ K)
    (hy : ∀ i, y i ∈ K)
    (hd : ((Fintype.card ι - Flag.rank U : ℕ) : Cardinal) ≤ td K (range z ∪ range y)) :
    AlgebraicIndependent K (fun j : s => z j) := by
  obtain ⟨k,c,hz,_⟩ := lattice_coordinates hp hr
  apply independent_of_full
  rw [Fintype.card_coe,show s.card = Fintype.card ι - Flag.rank U by have := hp.1; omega]
  apply hd.trans
  let L := IntermediateField.adjoin K (range (fun j : s => z j))
  apply td_le
  rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
  · rw [hz i]
    apply L.add_mem (L.algebraMap_mem (k i))
    apply L.sum_mem
    intro j _
    rw [Rat.smul_def]
    exact L.mul_mem (by rw [← map_ratCast (algebraMap K ℂ)]; exact L.algebraMap_mem _) (IntermediateField.subset_adjoin _ _ (mem_range_self j))
  · exact L.algebraMap_mem ⟨_,hy i⟩

theorem lattice_affine {X Y : ι → ℂ}
    (hz : Satisfies K X Y z y) (hr : ∀ m ∈ U, rowAdd z m ∈ K)
    (hy : ∀ i, y i ∈ K)
    (hd : ((Fintype.card ι - Flag.rank U : ℕ) : Cardinal) ≤ td K (range z ∪ range y))
    (v : ι → ℂ) (hv : ∀ m ∈ U, rowAdd v m = 0) : Satisfies K X Y (z + v) y := by
  obtain ⟨s,hp⟩ := find_pivots U
  have hi := lattice_independent hp hr hy hd
  obtain ⟨k,c,hz',hv'⟩ := lattice_coordinates hp hr
  exact affine_from_coordinates hz hy hi k c hz' (hv' v hv)

end SEAC.Ax
