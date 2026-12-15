import SEAC.AxKernel
import SEAC.AxUpper

/-!
# Comparison over the original field and the common constant field

The matrix in the hypothesis may have coefficients in C. The strict
dimension inequality is used only for ordinary integer matrices.
-/

noncomputable section
namespace SEAC.Ax
open Set Cardinal Module Submodule
open EAC21.Arc
open scoped Classical
open IntermediateField

variable {K C E β ι κ τ : Type} [Field K] [Field C] [Field E]
    [Algebra K E] [Algebra C E] [Algebra K C] [IsScalarTower K C E]
    [Fintype ι] [Fintype κ] [Fintype τ] {x y : ι → E}

def StrictRows (K : Type) [Field K] [Algebra K E] (x y : ι → E) : Prop :=
  ∀ {α : Type} [Fintype α] (m : α → ι → ℤ), LinearIndependent ℤ m →
    0 < Fintype.card α → Fintype.card α < Fintype.card ι →
    (Fintype.card α : Cardinal) + 1 ≤
      deg K (range (dot x ∘ m) ∪ range (charEval y ∘ m))

omit [Fintype κ] in
theorem projection_mem (K : Type) [Field K] [Algebra K E] (x y : ι → E)
    (m : κ → ι → ℤ) : range (dot x ∘ m) ∪ range (charEval y ∘ m) ⊆
      adjoin K (range x ∪ range y) := by
  let F := adjoin K (range x ∪ range y)
  rintro _ (⟨j,rfl⟩|⟨j,rfl⟩)
  · exact F.sum_mem fun i _ => F.mul_mem (F.intCast_mem _)
      (subset_adjoin K (range x ∪ range y) (.inl (mem_range_self i)))
  · exact F.prod_mem fun i _ => F.pow_mem
      (subset_adjoin K (range x ∪ range y) (.inr (mem_range_self i))) _

theorem compare_degrees [CharZero C] {D : β → Derivation C E E}
    (hD : CommonConstants D) (hy : ∀ i, y i ≠ 0)
    (hd : deg K (range x ∪ range y) = Fintype.card ι)
    (hs : StrictRows K x y)
    (m : κ → ι → C) (hi : LinearIndependent C m)
    (ha : ∀ j, addMap D x (m j) = 0)
    (hv : ∀ b j, logMap C y (m j) (D b) = 0)
    (d : τ → β) (u : τ → E) (hu : ∀ j, u j ∈ range x ∪ range y)
    (hp : ∀ j i, D (d j) (u i) = if i = j then 1 else 0)
    (hb : Fintype.card ι ≤ Fintype.card κ + Fintype.card τ)
    (hn : ¬ ∀ i, ∃ c : C, algebraMap C E c = y i) :
    deg K (range x ∪ range y) = deg C (range x ∪ range y) := by
  let S := range x ∪ range y
  let B := span C (range m)
  let G := logMap C y
  let A := addMap D x
  let J := LinearMap.ker G
  have hS : deg C S < ℵ₀ := ((deg_anti K C _).trans_eq hd).trans_lt natCast_lt_aleph0
  obtain ⟨r,hr⟩ := Cardinal.lt_aleph0.mp hS
  have hlo : Fintype.card τ + finrank C (B.map G) ≤ r := by
    exact_mod_cast (log_lower hD hy hS (fun i => .inr (mem_range_self i)) m hv d u hu hp).trans_eq hr
  have hcomp : Fintype.card κ + finrank C (J.map A) ≤
      finrank C J + finrank C (B.map G) := by
    rw [← finrank_span_eq_card hi]
    apply rank_comparison G A B
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact ha j
  have hlt : finrank C J < Fintype.card ι := log_kernel_lt hD hy hn
  by_cases hz : finrank C J = 0
  · apply le_antisymm _ (deg_anti K C _)
    rw [hd]
    exact (Nat.cast_le.mpr (show Fintype.card ι ≤ r by omega)).trans_eq hr.symm
  obtain ⟨s,hc,n,hni,hfix⟩ := kernel_characters hD hy
  have he : Fintype.card s = finrank C J := (Fintype.card_coe s).trans hc
  have hg := hs n hni (he.symm ▸ Nat.pos_of_ne_zero hz) (he.trans_lt hlt)
  have h₁ := deg_exchange C (projection_mem K x y n)
  have h₂ := projection_upper hD x y hy n hfix
  have hh : (r : Cardinal) + (Fintype.card s + (1 : Cardinal)) ≤
      Fintype.card ι + (finrank C (J.map A) : Cardinal) :=
    (add_le_add hr.ge hg).trans (h₁.trans (add_le_add hd.le h₂))
  have : r + (Fintype.card s + 1) ≤ Fintype.card ι + finrank C (J.map A) := by
    exact_mod_cast hh
  omega

end SEAC.Ax
