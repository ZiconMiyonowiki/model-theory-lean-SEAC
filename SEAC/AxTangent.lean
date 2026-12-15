import SEAC.AxLinear
import SEAC.AxDegree

/-!
# Closed logarithmic columns vanishing on several derivations

The Lie calculation only needs common constants. It does not require
the distinguished derivations to commute with one another.
-/

noncomputable section
namespace SEAC.Ax
open Set Cardinal Module Submodule
open EAC21.Arc
open scoped Classical
open IntermediateField

variable {C E β ι κ : Type} [Field C] [Field E] [Algebra C E]
    {D : β → Derivation C E E}

abbrev Form (C E : Type) [Field C] [Field E] [Algebra C E] := Derivation C E E → E

theorem descent_rank [Fintype ι] (hD : CommonConstants D)
    (w : ι → Form C E) (hw : ∀ b i δ, D b (w i δ) = w i ⁅D b,δ⁆) :
    finrank C (span C (range w)) ≤ finrank E (span E (range w)) := by
  obtain ⟨s,hs,hm,hc⟩ := select_columns (M := E) w
  have hl : span C (range w) ≤ span C (w '' (s : Set ι)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    obtain ⟨a,ha⟩ := (mem_span_image_finset_iff_exists_fun' E).mp (hm j)
    obtain ⟨c,hc'⟩ := constant_coefficients D hD w hw s hs j a ha
    refine (mem_span_image_finset_iff_exists_fun' C).mpr ⟨c,?_⟩
    rw [← ha]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← hc' i hi,IsScalarTower.algebraMap_smul]
  rw [← hc]
  have : FiniteDimensional C (span C (w '' (s : Set ι))) :=
    Module.Finite.span_of_finite C (s.finite_toSet.image w)
  apply (Submodule.finrank_mono hl).trans
  rw [image_eq_range]
  exact (finrank_range_le_card (R := C) (fun i : s => w i)).trans_eq (Fintype.card_coe s)

def evaluateAt (D : κ → Derivation C E E) : Form C E →ₗ[E] (κ → E) where
  toFun w := w ∘ D
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem eval_bound [Fintype κ] (B : Submodule E (Form C E)) [FiniteDimensional E B]
    (w : ι → Form C E) (hw : ∀ i, w i ∈ B)
    (d : κ → Derivation C E E) (u : κ → E) (hu : ∀ j, coord C (u j) ∈ B)
    (hv : ∀ j i, w i (d j) = 0)
    (hp : ∀ j i, d j (u i) = if i = j then 1 else 0) :
    Fintype.card κ + finrank E (span E (range w)) ≤ finrank E B := by
  let f := evaluateAt d
  let p (i : κ) := f (coord C (u i))
  have hi : LinearIndependent E p := by
    apply pivot_over (Function.Embedding.refl _)
    · intro j
      change d j (u j) ≠ 0
      simp [hp]
    · intro j i h
      change d i (u j) = 0
      simp [hp,h]
  have h₁ : span E (range p) ≤ B.map f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact ⟨_,hu j,rfl⟩
  have h₂ : span E (range w) ≤ B ⊓ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨hw i,funext fun j => hv j i⟩
  rw [← finrank_span_eq_card hi,← map_rank f B]
  exact add_le_add (Submodule.finrank_mono h₁) (Submodule.finrank_mono h₂)

theorem tangent_bound [CharZero C] [Fintype ι] [Fintype κ]
    (hD : CommonConstants D) {S : Set E} (hS : deg C S < ℵ₀)
    (w : ι → Form C E) (hw : ∀ b i δ, D b (w i δ) = w i ⁅D b,δ⁆)
    (hm : ∀ i, w i ∈ span E (coord C '' S)) (hv : ∀ b i, w i (D b) = 0)
    (d : κ → β) (u : κ → E) (hu : ∀ j, u j ∈ S)
    (hp : ∀ j i, D (d j) (u i) = if i = j then 1 else 0) :
    ((Fintype.card κ + finrank C (span C (range w)) : ℕ) : Cardinal) ≤ deg C S := by
  let K := adjoin C S
  obtain ⟨t,ht⟩ := exists_isTranscendenceBasis C K
  have hc : #t = deg C S := ht.cardinalMk_eq_trdeg
  have : Finite t := mk_lt_aleph0_iff.mp (hc.trans_lt hS)
  let : Fintype t := Fintype.ofFinite t
  let b := fun i : t => coord C (algebraMap K E i.val)
  let B := span E (range b)
  have hall (z : E) (hz : z ∈ S) : coord C z ∈ B :=
    coord_mem_span_basis ht (⟨z,subset_adjoin _ _ hz⟩ : K)
  have hle : span E (coord C '' S) ≤ B := by
    apply Submodule.span_le.mpr
    rintro _ ⟨z,hz,rfl⟩
    exact hall z hz
  have : FiniteDimensional E B := Module.Finite.span_of_finite E (Set.finite_range b)
  have he := eval_bound B w (fun i => hle (hm i)) (D ∘ d) u (fun i => hall _ (hu i))
    (fun j i => hv (d j) i) hp
  rw [← hc,mk_fintype,Nat.cast_le]
  exact (add_le_add le_rfl (descent_rank hD w hw)).trans (he.trans (finrank_range_le_card b))

end SEAC.Ax
