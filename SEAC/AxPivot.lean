import SEAC.AxLinear
import SEAC.FlagRational

/-!
# Integer row witnesses with specified pivots
-/

noncomputable section
namespace SEAC.Ax
open Set Cardinal Module Submodule
open EAC21.Arc
open scoped Classical
open SEAC.Flag

variable {C V ι : Type} [Field C] [AddCommGroup V] [Module C V] [Fintype ι]

theorem pivot_relation (w : ι → V) (s : Finset ι)
    (hm : ∀ i, w i ∈ span C (w '' (s : Set ι))) (j : ↥(sᶜ)) :
    ∃ c : ι → C, c j ≠ 0 ∧ (∀ k : ↥(sᶜ), j ≠ k → c k = 0) ∧ ∑ i, c i • w i = 0 := by
  obtain ⟨a,ha⟩ := (mem_span_image_finset_iff_exists_fun' C).mp (hm j)
  let c (i : ι) := (if i ∈ s then a i else 0) - (if i = j.val then 1 else 0)
  have hj : j.val ∉ s := Finset.mem_compl.mp j.property
  refine ⟨c,by simp [c,hj],?_,?_⟩
  · intro k h
    have hk := Finset.mem_compl.mp k.property
    have hkj : k.val ≠ j.val := fun e => h (Subtype.ext e.symm)
    simp [c,hk,hkj]
  · simp only [c,sub_smul,Finset.sum_sub_distrib,ite_smul,zero_smul,one_smul,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,ha,sub_self]

def zrow (C : Type) [Field C] (m : Row ι) : ι → C := fun i => (m i : C)

theorem rational_to_int {A : Submodule ℚ ℂ} {z : ι → ℂ} (s : Finset ι)
    (hm : ∀ i, (A.mkQ ∘ z) i ∈ span ℚ ((A.mkQ ∘ z) '' (s : Set ι)))
    (j : ↥(sᶜ)) :
    ∃ m : Row ι, m j ≠ 0 ∧ (∀ k : ↥(sᶜ), j ≠ k → m k = 0) ∧ rowAdd z m ∈ A := by
  obtain ⟨c,hj,h0,he⟩ := pivot_relation (A.mkQ ∘ z) s hm j
  obtain ⟨d,hd,m,hm⟩ := common_denominator c
  have h (i : ι) : (m i : ℚ) = (d : ℚ) * c i := congrFun hm.symm i
  refine ⟨m,?_,?_,?_⟩
  · have hn : (m j : ℚ) ≠ 0 := by rw [h]; exact mul_ne_zero (by exact_mod_cast hd) hj
    exact_mod_cast hn
  · intro k hk
    have hx : (m k : ℚ) = 0 := by rw [h,h0 k hk,mul_zero]
    exact_mod_cast hx
  · have hq : ∑ i, (m i : ℚ) • (A.mkQ ∘ z) i = 0 := by
      simp only [h,mul_smul,← Finset.smul_sum,he,smul_zero]
    have hx : A.mkQ (rowAdd z m) = 0 := by
      unfold rowAdd
      simp only [← zsmul_eq_mul,map_sum,map_zsmul]
      simpa only [Function.comp_apply,Int.cast_smul_eq_zsmul] using hq
    rwa [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at hx

end SEAC.Ax
