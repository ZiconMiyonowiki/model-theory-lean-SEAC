import SEAC.AxLogs

/-!
# Integral characters associated to the constant kernel

First select independent logarithmic columns over the common constants.
Each missing pivot gives a constant-coefficient relation. The degree
test in EAC21 preserves the pivot and turns it into an integral row.
-/

noncomputable section
namespace SEAC.Ax
open Set Cardinal Module Submodule
open EAC21.Arc
open scoped Classical

variable {C E β ι κ : Type} [Field C] [Field E] [Algebra C E]
    {D : β → Derivation C E E} [Fintype ι] {y : ι → E}

theorem kernel_characters [CharZero C] (hD : CommonConstants D) (hy : ∀ i, y i ≠ 0) :
    ∃ s : Finset ι, s.card = finrank C (LinearMap.ker (logMap C y)) ∧
      ∃ m : s → ι → ℤ, LinearIndependent ℤ m ∧
        ∀ j, ∃ c : C, algebraMap C E c = charEval y (m j) := by
  let w := dlog C ∘ y
  obtain ⟨s,_,hm,hc⟩ := select_columns (M := C) w
  have hcard : (sᶜ).card = finrank C (LinearMap.ker (logMap C y)) := by
    have h := (lin C w).finrank_range_add_finrank_ker
    rw [Module.finrank_pi,lin_range,← hc] at h
    rw [Finset.card_compl]
    change _ = finrank C (LinearMap.ker (lin C w))
    omega
  have hex (j : ↥(sᶜ)) : ∃ m : ι → ℤ, m j ≠ 0 ∧
      (∀ k : ↥(sᶜ), j ≠ k → m k = 0) ∧ ∃ a : C, algebraMap C E a = charEval y m := by
    obtain ⟨c,hj,h0,he⟩ := pivot_relation w s hm j
    have hr (δ : Derivation C E E) :
        ∑ i, algebraMap C E (c i) * (δ (y i) / y i) = δ 0 := by
      have hh := congrFun he δ
      simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,w,Function.comp_apply,dlog_apply] at hh
      simpa only [Algebra.smul_def,map_zero] using hh
    obtain ⟨m,hj',h0',ha⟩ := algebraicCharacter c j hj y hy 0 hr
    exact ⟨m,hj',fun k h => h0' _ (h0 k h),hD _ (fun b => kill_algebraic (D b) ha)⟩
  choose m h using hex
  let p : ↥(sᶜ) ↪ ι := ⟨Subtype.val,Subtype.val_injective⟩
  exact ⟨sᶜ,hcard,m,pivot_independent p m (fun j => (h j).1) (fun j => (h j).2.1),
    fun j => (h j).2.2⟩

theorem log_lower [CharZero C] [Fintype κ] {τ : Type} [Fintype τ]
    (hD : CommonConstants D) (hy : ∀ i, y i ≠ 0) {S : Set E}
    (hS : deg C S < ℵ₀) (hmem : ∀ i, y i ∈ S)
    (m : κ → ι → C) (hv : ∀ b j, logMap C y (m j) (D b) = 0)
    (d : τ → β) (u : τ → E) (hu : ∀ j, u j ∈ S)
    (hp : ∀ j i, D (d j) (u i) = if i = j then 1 else 0) :
    ((Fintype.card τ + finrank C ((span C (range m)).map (logMap C y)) : ℕ) : Cardinal) ≤
      deg C S := by
  rw [map_span_range]
  exact tangent_bound hD hS _ (fun b j δ => logMap_comm hy _ _ _ (hv b j))
    (fun j => logMap_mem _ hmem (m j)) hv d u hu hp

end SEAC.Ax
