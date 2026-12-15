import SEAC.HeightSpan

/-!
# Relative multiplicative relations

For a tuple β of reference elements, the relative rows are the rows m
for which some positive power of y^m is an integer monomial in β.
Projection of the full relation space gives the relative rational span.
The projected basis has bounded integral lifts on both sets of coordinates.
-/

noncomputable section
namespace SEAC.Height
open Set Polynomial NumberField _root_.Height
open scoped Classical IntermediateField


variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def projectLeft : ((ι ⊕ κ) → ℚ) →ₗ[ℚ] (ι → ℚ) where
  toFun x i := x (Sum.inl i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def relativeRows (y : ι → ℂ) (β : κ → ℂ) : Set (ι → ℚ) :=
  {v | ∃ (m : ι → ℤ) (n : ℕ) (b : κ → ℤ), 0 < n ∧
    word y m ^ n = word β b ∧ ratRow m = v}

def boundedRelativeRows (y : ι → ℂ) (β : κ → ℂ) (B : ℝ) : Set (ι → ℚ) :=
  {v | ∃ (m : ι → ℤ) (b : κ → ℤ), word y m = word β b ∧
    (∀ i, |(m i : ℝ)| ≤ B) ∧ (∀ j, |(b j : ℝ)| ≤ B) ∧ ratRow m = v}

theorem word_sum (y : ι → ℂ) (β : κ → ℂ) (r : ι ⊕ κ → ℤ) :
    word (Sum.elim y β) r = word y (r ∘ Sum.inl) * word β (r ∘ Sum.inr) := by
  unfold word
  rw [Fintype.prod_sum_type]
  rfl

theorem word_ne_zero {β : κ → ℂ} (hβ : ∀ j, β j ≠ 0) (b : κ → ℤ) :
    word β b ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ (hβ j)

theorem relative_projection (y : ι → ℂ) (β : κ → ℂ) (hβ : ∀ j, β j ≠ 0) :
    Submodule.span ℚ (projectLeft '' torsionRows (Sum.elim y β)) =
      Submodule.span ℚ (relativeRows y β) := by
  apply le_antisymm
  · apply Submodule.span_mono
    rintro _ ⟨_,⟨r,⟨n,hn,he⟩,rfl⟩,rfl⟩
    rw [word_sum, mul_pow] at he
    refine ⟨r ∘ Sum.inl,n,fun j => (-(n : ℤ)) * r (Sum.inr j),hn,?_,rfl⟩
    rw [word_scale β (fun j => r (Sum.inr j)),zpow_neg,zpow_natCast]
    exact eq_inv_of_mul_eq_one_left he
  · apply Submodule.span_le.mpr
    rintro _ ⟨m,n,b,hn,he,rfl⟩
    let r : ι ⊕ κ → ℤ := Sum.elim (fun i => (n : ℤ)*m i) (fun j => (-1 : ℤ)*b j)
    have hr : word (Sum.elim y β) r = 1 := by
      rw [word_sum]
      change word y (fun i => (n : ℤ)*m i) * word β (fun j => (-1 : ℤ)*b j) = 1
      rw [word_scale,word_scale,zpow_natCast,zpow_neg_one,he,
        mul_inv_cancel₀ (word_ne_zero hβ b)]
    apply (Submodule.smul_mem_iff _ (by exact_mod_cast hn.ne' : (n : ℚ) ≠ 0)).mp
    apply Submodule.subset_span
    refine ⟨ratRow r,⟨r,torsionRow_of_one hr,rfl⟩,?_⟩
    ext i
    change (((n : ℤ) * m i : ℤ) : ℚ) = (n : ℚ) * (m i : ℚ)
    rw [Int.cast_mul,Int.cast_natCast]

theorem projected_small {d : ℕ} {H : ℝ} (y : ι → ℂ) (β : κ → ℂ) :
    projectLeft '' smallRows d H (Sum.elim y β) ⊆
      boundedRelativeRows y β (rowBound d H (Fintype.card (ι ⊕ κ))) := by
  rintro _ ⟨_,⟨r,he,hb,rfl⟩,rfl⟩
  rw [word_sum] at he
  refine ⟨r ∘ Sum.inl,fun j => (-1 : ℤ)*r (Sum.inr j),?_,fun i => hb (Sum.inl i),?_,rfl⟩
  · rw [word_scale β (fun j => r (Sum.inr j)),zpow_neg_one]
    exact eq_inv_of_mul_eq_one_left he
  · intro j
    simpa only [neg_one_mul,Int.cast_neg,abs_neg] using hb (Sum.inr j)

theorem relative_short_basis {d : ℕ} {H : ℝ} (hH : 1 ≤ H)
    (y : ι → ℂ) (β : κ → ℂ) (hy : ∀ i, y i ≠ 0) (hβ : ∀ j, β j ≠ 0)
    (ey : ∀ i, Equation d H (y i)) (eβ : ∀ j, Equation d H (β j)) :
    ∃ b : Set (ι → ℚ), b.Finite ∧
      b ⊆ boundedRelativeRows y β (rowBound d H (Fintype.card (ι ⊕ κ))) ∧
      LinearIndependent ℚ ((↑) : b → (ι → ℚ)) ∧
      Submodule.span ℚ b = Submodule.span ℚ (relativeRows y β) := by
  have hn : ∀ k, Sum.elim y β k ≠ 0 := by rintro (i|j); exact hy i; exact hβ j
  have hg : ∀ k, Equation d H (Sum.elim y β k) := by rintro (i|j); exact ey i; exact eβ j
  obtain ⟨b,hb,hs,hli,he⟩ := projected_short_basis projectLeft hH (Sum.elim y β) hn hg
  exact ⟨b,hb,hs.trans (projected_small y β),hli,he.trans (relative_projection y β hβ)⟩

end SEAC.Height
