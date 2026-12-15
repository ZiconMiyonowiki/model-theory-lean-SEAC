import SEAC.AxLogs

/-!
# A projected tuple over the common constants
-/

noncomputable section
namespace SEAC.Ax
open Set Cardinal Module Submodule
open EAC21.Arc
open scoped Classical
open IntermediateField

variable {C E β ι κ : Type} [Field C] [Field E] [Algebra C E]
    {D : β → Derivation C E E} [Fintype ι] [Fintype κ]

theorem deg_from_differentials (hD : CommonConstants D)
    (x y : ι → E) (hc : ∀ i, ∃ c : C, algebraMap C E c = y i) :
    deg C (range x ∪ range y) ≤
      finrank C (span C (range (fun i b => D b (x i)))) := by
  let w (i : ι) (b : β) := D b (x i)
  obtain ⟨s,_,hm,hr⟩ := span_columns (K := C) w
  let u : s → E := fun i => x i
  let F := adjoin C (range u)
  have hu (i : s) : x i ∈ F := subset_adjoin _ _ (mem_range_self (f := u) i)
  have hf (i : ι) : x i ∈ F := by
    obtain ⟨a,ha⟩ := hm i
    have h (b : β) : D b (x i - ∑ j : s, a j • x j) = 0 := by
      rw [map_sub,map_sum]
      simp only [Derivation.map_smul]
      apply sub_eq_zero.mpr
      simpa only [Finset.sum_apply,Pi.smul_apply,w] using (congrFun ha b).symm
    obtain ⟨c,hc'⟩ := hD _ h
    rw [← sub_add_cancel (x i) (∑ j : s, a j • x j),← hc']
    apply F.add_mem (F.algebraMap_mem _)
    exact F.sum_mem fun j _ => by
      rw [Algebra.smul_def]
      exact F.mul_mem (F.algebraMap_mem _) (hu j)
  have hle : deg C (range x ∪ range y) ≤ deg C (range u) := by
    apply deg_le
    rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact hf i
    · obtain ⟨c,e⟩ := hc i
      rw [← e]
      exact F.algebraMap_mem c
  rw [← hr,← Fintype.card_coe]
  exact hle.trans (deg_range_le C u)

theorem projection_upper (hD : CommonConstants D) (x y : ι → E)
    (hy : ∀ i, y i ≠ 0) (m : κ → ι → ℤ)
    (hc : ∀ j, ∃ c : C, algebraMap C E c = charEval y (m j)) :
    deg C (range (dot x ∘ m) ∪ range (charEval y ∘ m)) ≤
      finrank C ((LinearMap.ker (logMap C y)).map (addMap D x)) := by
  apply (deg_from_differentials hD _ _ hc).trans
  apply Nat.cast_le.mpr
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  refine ⟨zrow C (m j),?_,funext fun b => addMap_dot D x (m j) b⟩
  apply LinearMap.mem_ker.mpr
  funext δ
  obtain ⟨c,hc'⟩ := hc j
  rw [logMap_char hy,← hc',δ.map_algebraMap,zero_div]
  rfl

end SEAC.Ax
