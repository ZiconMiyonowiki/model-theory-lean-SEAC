import SEAC.Slopes
import SEAC.RankLaws

/-!
# A hyperplane through a given generic tuple

If its value were algebraic over the parameters, independent coefficients,
and a lower-dimensional projection, each coordinate would be algebraic over
that same field. Interchange a coefficient with the unused one and subtract.
-/

noncomputable section
namespace SEAC.Geo
open Cardinal IntermediateField
open scoped Classical

variable {ι : Type} [Fintype ι] {K : Base ℂ}
  {x : ι → ℂ} {l : Option ι → ℂ} {T : Set ℂ}

def form (l : Option ι → ℂ) (x : ι → ℂ) : ℂ := ∑ i, l (some i) * x i

theorem form_mem (K : Base ℂ) (l : Option ι → ℂ) (x : ι → ℂ) :
    form l x ∈ extend (extend K (Set.range l)) (Set.range x) := by
  exact IntermediateField.sum_mem _ fun i _ => IntermediateField.mul_mem _
    (le_extend _ _ (subset_extend K (Set.range l) ⟨some i,rfl⟩))
    (subset_extend _ (Set.range x) ⟨i,rfl⟩)

omit [Fintype ι] in
theorem swaps_range {f : ℂ →ₐ[ℚ] ℂ} {i : ι} (e₀ : f (l none) = l (some i))
    (e₁ : f (l (some i)) = l none) (eh : ∀ j, j ≠ i → f (l (some j)) = l (some j)) :
    f '' Set.range l = Set.range l := by
  ext c
  constructor
  · rintro ⟨_,⟨j,rfl⟩,rfl⟩
    cases j with
    | none => exact ⟨some i,e₀.symm⟩
    | some j =>
      by_cases h : j = i
      · subst j; exact ⟨none,e₁.symm⟩
      exact ⟨some j,(eh j h).symm⟩
  · rintro ⟨j,rfl⟩
    cases j with
    | none => exact ⟨_, ⟨some i,rfl⟩,e₁⟩
    | some j =>
      by_cases h : j = i
      · subst j; exact ⟨_,⟨none,rfl⟩,e₀⟩
      exact ⟨_,⟨some j,rfl⟩,eh j h⟩

theorem swapped_form {σ : ℂ ≃+* ℂ} {i : ι} (hx : ∀ j, σ (x j) = x j)
    (e₁ : σ (l (some i)) = l none) (eh : ∀ j, j ≠ i → σ (l (some j)) = l (some j)) :
    form l x - σ (form l x) = (l (some i) - l none) * x i := by
  rw [form, map_sum, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · rw [map_mul,e₁,hx,sub_mul]
  · intro j _ hji
    rw [map_mul,eh j hji,hx,sub_self]
  · simp

omit [Fintype ι] in
theorem invariant_field (i : ι)
    (σ : ℂ ≃+* ℂ) (hσ : ∀ c ∈ extend K (Set.range x), σ c = c)
    (e₀ : σ (l none) = l (some i)) (e₁ : σ (l (some i)) = l none)
    (eh : ∀ j, j ≠ i → σ (l (some j)) = l (some j))
    (ht : T ⊆ extend K (Set.range x)) :
    (extend (extend K (Set.range l)) T).map σ.toRingHom.toRatAlgHom =
      extend (extend K (Set.range l)) T := by
  let f := σ.toRingHom.toRatAlgHom
  let L := extend (extend K (Set.range l)) T
  have hk : K.map f = K := by
    ext c
    constructor
    · rintro ⟨b,hb,rfl⟩
      have he : f b = b := hσ b (le_extend _ _ hb)
      change f b ∈ K
      rw [he]
      exact hb
    · intro h
      exact ⟨c,h,hσ c (le_extend _ _ h)⟩
  have htt : f '' T = T := by
    ext c
    constructor
    · rintro ⟨b,hb,rfl⟩
      have he : f b = b := hσ b (ht hb)
      rw [he]
      exact hb
    · exact fun h => ⟨c,h,hσ c (ht h)⟩
  have hl' := swaps_range (f := f) (l := l) (i := i) e₀ e₁ eh
  have hL : L.map f = L := by
    unfold L
    rw [map_extend,map_extend,hk,hl',htt]
  exact hL

theorem from_diff {B : Base ℂ} {c d t : ℂ} (ht : t ∈ B) (hn : t ≠ 0)
    (hc : IsAlgebraic B c) (hd : IsAlgebraic B d) {u : ℂ} (e : c - d = t * u) :
    IsAlgebraic B u := by
  let A := algebraicClosure B ℂ
  have hA : t ∈ A := A.algebraMap_mem (⟨t,ht⟩ : B)
  have h₁ : c ∈ A := mem_algebraicClosure_iff.mpr hc
  have h₂ : d ∈ A := mem_algebraicClosure_iff.mpr hd
  have h₃ := A.sub_mem h₁ h₂
  rw [e] at h₃
  have H := A.div_mem h₃ hA
  rw [mul_div_cancel_left₀ _ hn] at H
  exact mem_algebraicClosure_iff.mp H

set_option maxHeartbeats 500000 in
theorem coordinate_alg (hl : Function.Injective l) (i : ι)
    (σ : ℂ ≃+* ℂ) (hσ : ∀ c ∈ extend K (Set.range x), σ c = c)
    (e₀ : σ (l none) = l (some i)) (e₁ : σ (l (some i)) = l none)
    (eh : ∀ j, j ≠ i → σ (l (some j)) = l (some j))
    (ht : T ⊆ extend K (Set.range x))
    (hc : IsAlgebraic (extend (extend K (Set.range l)) T) (form l x)) :
    IsAlgebraic (extend (extend K (Set.range l)) T) (x i) := by
  let L := extend (extend K (Set.range l)) T
  have hL := invariant_field (K := K) (x := x) (l := l) i σ hσ e₀ e₁ eh ht
  have hna : l (some i) - l none ≠ 0 :=
    sub_ne_zero.mpr (fun h => by cases hl h)
  have hs (j : Option ι) : l j ∈ L :=
    le_extend (extend K (Set.range l)) T (subset_extend K (Set.range l) ⟨j,rfl⟩)
  have hx (j : ι) : σ (x j) = x j := hσ _ (subset_extend K (Set.range x) ⟨j,rfl⟩)
  have hd : IsAlgebraic L (σ (form l x)) :=
    alg_map (K := L) (f := σ.toRingHom.toRatAlgHom) (c := form l x) hc hL
  exact from_diff (B := L) (c := form l x) (d := σ (form l x)) (u := x i)
    (t := l (some i) - l none) (L.sub_mem (hs (some i)) (hs none)) hna hc hd
    (swapped_form (σ := σ) (x := x) (l := l) (i := i) hx e₁ eh)

end SEAC.Geo
