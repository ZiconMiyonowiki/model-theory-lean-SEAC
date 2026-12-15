import SEAC.FlagMove

/-!
# All row-space ranks survive a generic move at once
-/

noncomputable section
namespace SEAC.Flag
open Set Cardinal
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ]


open IntermediateField

variable {K L : Base} {X Y : ι → ℂ} {S : Set ℂ}

def Preserved (K L : Base) (S : Set ℂ) : Prop :=
  ∀ T : Set ℂ, T ⊆ adjoin K S → td K T = td L T

theorem Preserved.transcendental (h : Preserved K L S) {t : ℂ} (ht : t ∈ adjoin K S)
    (hx : Transcendental K t) : Transcendental L t := by
  intro ha
  apply td_nonzero (S := {t}) (mem_singleton _) hx
  rw [h _ (singleton_subset_iff.mpr ht)]
  apply td_eq_zero
  rintro z (rfl : z = t)
  exact ha

theorem Preserved.free (h : Preserved K L (range X ∪ range Y)) (hf : Free K X Y) :
    Free L X Y := by
  intro u hu
  exact ⟨h.transcendental (rowAdd_mem (X := X)
    (fun i => subset_adjoin K (range X ∪ range Y) (Or.inl (mem_range_self i))) u) (hf u hu).1,
    h.transcendental (rowMul_mem (Y := Y)
      (fun i => subset_adjoin K (range X ∪ range Y) (Or.inr (mem_range_self i))) u) (hf u hu).2⟩

theorem Preserved.dimension (h : Preserved K L (range X ∪ range Y)) (U : Lattice ι) :
    dim L X Y U = dim K X Y U := by
  symm
  apply h
  rintro _ (⟨u,_,rfl⟩|⟨u,_,rfl⟩)
  · exact rowAdd_mem (X := X) (fun i => subset_adjoin K (range X ∪ range Y) (Or.inl (mem_range_self i))) u
  · exact rowMul_mem (Y := Y) (fun i => subset_adjoin K (range X ∪ range Y) (Or.inr (mem_range_self i))) u

omit [Fintype ι] in
theorem Preserved.additive (h : Preserved K L (range X ∪ range Y)) :
    adim L X = adim K X :=
  (h _ (subset_union_left.trans (subset_adjoin _ _))).symm

omit [Fintype ι] [Fintype κ] in
theorem range_sum (X : ι → ℂ) (Y : κ → ℂ) :
    range (Sum.elim X Y) = range X ∪ range Y := by
  ext t
  constructor
  · rintro ⟨i|j,rfl⟩
    · exact .inl ⟨i,rfl⟩
    · exact .inr ⟨j,rfl⟩
  · rintro (⟨i,rfl⟩|⟨j,rfl⟩)
    · exact ⟨.inl i,rfl⟩
    · exact ⟨.inr j,rfl⟩

theorem move_preserved (hKL : K ≤ L) (hL : FiniteBase L) (x : ι → ℂ) :
    ∃ σ : ℂ ≃+* ℂ, Fixes σ K ∧ Preserved K L (range (σ ∘ x)) := by
  obtain ⟨σ,hσ,he⟩ := move_generic hKL hL x
  have h : td K (range (σ ∘ x)) = td L (range (σ ∘ x)) := by
    rw [he,range_comp,hσ.td_image]
  exact ⟨σ,hσ,fun _ ht => SEAC.Geo.td_preserved hKL ht
    ((td_range_le K _).trans_lt natCast_lt_aleph0) h⟩

theorem move_rows (hKL : K ≤ L) (hL : FiniteBase L) (hf : Free K X Y) :
    ∃ σ : ℂ ≃+* ℂ, Fixes σ K ∧ Free L (σ ∘ X) (σ ∘ Y) ∧
      (∀ U, dim L (σ ∘ X) (σ ∘ Y) U = dim K X Y U) ∧ adim L (σ ∘ X) = adim K X := by
  obtain ⟨σ,hσ,h⟩ := move_preserved hKL hL (Sum.elim X Y)
  have hp : Preserved K L (range (σ ∘ X) ∪ range (σ ∘ Y)) := by
    rw [range_comp,range_sum,image_union,← range_comp,← range_comp] at h
    exact h
  exact ⟨σ,hσ,hp.free (hf.map hσ),fun U => (hp.dimension U).trans (hσ.dim_image _ _ _),
    hp.additive.trans (hσ.adim_image _)⟩

end SEAC.Flag
