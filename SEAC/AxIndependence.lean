import SEAC.AxFrame
import SEAC.FlagFields

/-!
# Independence and affine dependencies over the base field
-/

noncomputable section
namespace SEAC.Ax
open Set Cardinal EAC21.Arc SEAC.Flag
open scoped Classical

variable {ι : Type} [Fintype ι] {K : Base} {A : Submodule ℚ ℂ}
    {z v : ι → ℂ}

theorem independent_of_full (h : (Fintype.card ι : Cardinal) ≤ td K (range z)) :
    AlgebraicIndependent K z := by
  obtain ⟨s,f,hi,he⟩ := basis_from_generators K z
  have hf : Function.Injective f := Function.Injective.of_comp hi.injective
  let := Fintype.ofInjective f hf
  have hc : #s = Fintype.card ι := le_antisymm (he.le.trans (td_range_le K z)) (h.trans he.ge)
  rw [mk_fintype] at hc
  have hb : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf,by exact_mod_cast hc⟩
  let e := Equiv.ofBijective f hb
  have hi' : AlgebraicIndependent K ((z ∘ e) ∘ e.symm) := hi.comp e.symm e.symm.injective
  simpa only [Function.comp_def,Equiv.apply_symm_apply] using hi'

theorem independent_if_exp_mem (sc : RelativeSC K A)
    (hi : LinearIndependent ℚ (A.mkQ ∘ z)) (hy : ∀ i, Complex.exp (z i) ∈ K) :
    AlgebraicIndependent K z := by
  apply independent_of_full
  apply (sc.2 z hi).trans
  apply td_le
  rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
  · exact IntermediateField.subset_adjoin _ _ (mem_range_self i)
  · exact (IntermediateField.adjoin K (range z)).algebraMap_mem ⟨_,hy i⟩

omit [Fintype ι] in
theorem independent_projection (sc : RelativeSC K A)
    (s : Finset ι) (hi : LinearIndependent ℚ (fun i : s => A.mkQ (z i)))
    (hy : ∀ i, Complex.exp (z i) ∈ K) :
    AlgebraicIndependent K (fun i : s => z i) :=
  independent_if_exp_mem sc hi (fun i => hy i)

def Tangent (A : Submodule ℚ ℂ) (z v : ι → ℂ) : Prop :=
  ∀ m : Row ι, rowAdd z m ∈ A → rowAdd v m = 0

theorem Tangent.rational (hv : Tangent A z v) (c : ι → ℚ)
    (hc : lin ℚ z c ∈ A) : lin ℚ v c = 0 := by
  obtain ⟨d,hd,m,hm⟩ := common_denominator c
  have h (x : ι → ℂ) : rowAdd x m = (d : ℚ) • lin ℚ x c := by
    rw [← map_smul,hm]
    change rowAdd x m = ∑ i, (m i : ℚ) • x i
    simp only [rowAdd,Int.cast_smul_eq_zsmul,zsmul_eq_mul]
  have he := hv m (by rw [h]; exact A.smul_mem _ hc)
  rw [h] at he
  exact (smul_eq_zero.mp he).resolve_left (by exact_mod_cast hd)

theorem affine_coordinates (sc : RelativeSC K A) {s : Finset ι}
    (hm : ∀ i, ∃ c : s → ℚ, ∑ j : s, c j • (A.mkQ ∘ z) j = (A.mkQ ∘ z) i) :
    ∃ (k : ι → K) (c : ι → s → ℚ),
      (∀ i, z i = k i + ∑ j : s, c i j • z j) ∧
      ∀ v, Tangent A z v → ∀ i, v i = ∑ j : s, c i j • v j := by
  choose c hc using hm
  let r (i : ι) := Pi.single i (1 : ℚ) - ∑ j : s, c i j • Pi.single j.val (1 : ℚ)
  have h (i : ι) (x : ι → ℂ) : lin ℚ x (r i) = x i - ∑ j : s, c i j • x j := by
    simp only [r,map_sub,map_sum,map_smul,lin_single]
  have hA (i : ι) : lin ℚ z (r i) ∈ A := by
    apply Submodule.Quotient.mk_eq_zero A |>.mp
    change A.mkQ (lin ℚ z (r i)) = 0
    rw [h,map_sub,map_sum]
    simp only [map_smul]
    exact sub_eq_zero.mpr (hc i).symm
  refine ⟨fun i => ⟨_,(sc.1 _ (hA i)).1⟩,c,fun i => ?_,fun v hv i => ?_⟩
  · change z i = lin ℚ z (r i) + _
    rw [h,sub_add_cancel]
  · exact sub_eq_zero.mp ((h i v).symm.trans (hv.rational (r i) (hA i)))

end SEAC.Ax
