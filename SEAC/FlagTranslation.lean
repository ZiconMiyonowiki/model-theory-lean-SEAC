import SEAC.FlagReduce

/-!
# Prescribed multiplicative translates
-/

noncomputable section
namespace SEAC.Flag
open Set Cardinal
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ]


open IntermediateField

variable {K : Base} {A : Submodule ℚ ℂ} {X Y a : ι → ℂ}
variable {U V : Lattice ι} {b : ℕ}

def Translated (K : Base) (X Y a : ι → ℂ) : Prop :=
  ∃ σ : ℂ ≃+* ℂ, Fixes σ K ∧ ∀ i, σ (Y i) = a i * Complex.exp (σ (X i))

theorem rowMul_div (Y a : ι → ℂ) (u : Row ι) :
    rowMul (Y / a) u = rowMul Y u / rowMul a u := by
  simp only [rowMul,Pi.div_apply,div_zpow,Finset.prod_div_distrib]

theorem dim_div (X Y : ι → ℂ) (ha : ∀ i, a i ≠ 0) (hka : ∀ i, a i ∈ K) (U : Lattice ι) :
    dim K X (Y / a) U = dim K X Y U := by
  have hK (L : IntermediateField K ℂ) (u : Row ι) : rowMul a u ∈ L :=
    L.algebraMap_mem (⟨_,rowMul_mem hka u⟩ : K)
  apply le_antisymm
  · apply td_le
    rintro _ (⟨u,hu,rfl⟩|⟨u,hu,rfl⟩)
    · exact subset_adjoin K _ (.inl ⟨u,hu,rfl⟩)
    · rw [rowMul_div]
      exact (adjoin K (values X Y U)).div_mem (subset_adjoin K _ (.inr ⟨u,hu,rfl⟩)) (hK _ u)
  · apply td_le
    rintro _ (⟨u,hu,rfl⟩|⟨u,hu,rfl⟩)
    · exact subset_adjoin K _ (.inl ⟨u,hu,rfl⟩)
    · have h := (adjoin K (values X (Y / a) U)).mul_mem
        (subset_adjoin K _ (.inr ⟨u,hu,rfl⟩)) (hK _ u)
      rwa [rowMul_div,div_mul_cancel₀ _ (rowMul_ne ha u)] at h

theorem Free.div (hf : Free K X Y) (ha : ∀ i, a i ≠ 0) (hka : ∀ i, a i ∈ K) :
    Free K X (Y / a) := by
  intro u hu
  refine ⟨(hf _ hu).1,?_⟩
  rw [rowMul_div]
  intro h
  apply (hf _ hu).2
  have hm := (algebraicClosure K ℂ).mul_mem (mem_algebraicClosure_iff.mpr h)
    (mem_algebraicClosure_iff.mpr (alg_mem (rowMul_mem hka u)))
  rw [div_mul_cancel₀ _ (rowMul_ne ha u)] at hm
  exact mem_algebraicClosure_iff.mp hm

theorem Rotund.div (hr : Rotund K X Y) (ha : ∀ i, a i ≠ 0) (hka : ∀ i, a i ∈ K) :
    Rotund K X (Y / a) := by
  intro U hu
  rw [dim_div X Y ha hka]
  exact hr U hu

theorem properCritical_div (X Y : ι → ℂ) (ha : ∀ i, a i ≠ 0) (hka : ∀ i, a i ∈ K) :
    ProperCritical K X (Y / a) ↔ ProperCritical K X Y := by
  unfold ProperCritical Critical
  simp_rw [dim_div X Y ha hka]

theorem adjacent_div (ha : ∀ i, a i ≠ 0) (hka : ∀ i, a i ∈ K) :
    Adjacent K X (Y / a) U V ↔ Adjacent K X Y U V := by
  unfold Adjacent Critical
  simp_rw [dim_div X Y ha hka]

theorem Chain.div (hc : Chain K X Y b U V) (ha : ∀ i, a i ≠ 0) (hka : ∀ i, a i ∈ K) :
    Chain K X (Y / a) b U V := by
  induction hc with
  | refl => exact .refl
  | step _ h hb ih => exact .step ih ((adjacent_div ha hka).mpr h) hb

theorem Cases.div (hc : Cases K X Y) (ha : ∀ i, a i ≠ 0) (hka : ∀ i, a i ∈ K) :
    Cases K X (Y / a) := by
  rw [Cases,properCritical_div X Y ha hka]
  exact hc.imp_right fun h => h.imp_right fun h' => h'.imp_left fun hs => Chain.div hs ha hka

omit [Fintype ι] in
theorem translated_of_solved (ha : ∀ i, a i ≠ 0) (hka : ∀ i, a i ∈ K)
    (h : Solved K X (Y / a)) : Translated K X Y a := by
  obtain ⟨σ,hσ,he⟩ := h
  refine ⟨σ,hσ,fun i => ?_⟩
  have e := he i
  rw [Pi.div_apply,map_div₀,hσ _ (hka i)] at e
  rw [mul_comm]
  exact (div_eq_iff (ha i)).mp e

theorem reduceTranslated (solve : StrictInput BasicCases) (sc : RelativeSC K A)
    (hK : FiniteBase K) (ha : ∀ i, a i ≠ 0) (hka : ∀ i, a i ∈ K)
    (hy : ∀ i, Y i ≠ 0) (hf : Free K X Y) (hr : Rotund K X Y)
    (hd : dim K X Y ⊤ = Fintype.card ι) (hc : Cases K X Y) : Translated K X Y a :=
  translated_of_solved ha hka (reduce solve sc hK (fun i => div_ne_zero (hy i) (ha i))
    (hf.div ha hka) (hr.div ha hka) ((dim_div X Y ha hka ⊤).trans hd) (hc.div ha hka))

theorem Translated.generic (h : Translated K X Y a) :
    ∃ z : ι → ℂ, (∃ σ : ℂ ≃+* ℂ, Fixes σ K ∧ σ ∘ X = z ∧
      σ ∘ Y = a * (Complex.exp ∘ z)) ∧
      td K (range z ∪ range (a * (Complex.exp ∘ z))) = dim K X Y ⊤ := by
  obtain ⟨σ,hσ,he⟩ := h
  have h' : σ ∘ Y = a * (Complex.exp ∘ (σ ∘ X)) := funext he
  exact ⟨_,⟨σ,hσ,rfl,h'⟩,by rw [← h',← dim_top,hσ.dim_image]⟩

end SEAC.Flag
