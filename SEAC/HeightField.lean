import Mathlib.NumberTheory.Height.NumberField
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings

/-!
# Heights on an arbitrary number field

The height in this file is the unnormalized number-field height. Its
comparison with the absolute logarithmic height will include the degree.
-/

noncomputable section
namespace SEAC.Height
open Set Polynomial NumberField _root_.Height
open scoped Classical IntermediateField


variable {K : Type*} [Field K] [NumberField K]

theorem place_le_mulHeight (x : K) (w : InfinitePlace K) : w x ≤ mulHeight₁ x := by
  let p : InfinitePlace K → ℝ := fun v => max (v x) 1 ^ v.mult
  have hp (v) : 1 ≤ p v := one_le_pow₀ (le_max_right _ _)
  have h₁ : w x ≤ p w := (le_max_left _ _).trans
    (le_self_pow₀ (le_max_right _ _) InfinitePlace.mult_ne_zero)
  have h₂ : p w ≤ ∏ v, p v := by
    simpa using (Finset.prod_le_prod_of_subset_of_one_le₀ (f := p)
      (Finset.subset_univ {w}) (fun i _ => zero_le_one.trans (hp i)) (fun i _ _ => hp i))
  rw [NumberField.mulHeight₁_eq]
  exact (h₁.trans h₂).trans <| le_mul_of_one_le_right
    (zero_le_one.trans (Finset.one_le_prod₀ (fun i _ => hp i)))
    (one_le_finprod fun _ => le_max_right _ _)

theorem norm_le_mulHeight (x : K) (σ : K →+* ℂ) : ‖σ x‖ ≤ mulHeight₁ x :=
  (InfinitePlace.le_iff_le x _).mp (place_le_mulHeight x) σ

theorem integral_of_mulHeight_lt_two {x : K} (h : mulHeight₁ x < 2) :
    IsIntegral ℤ x := by
  obtain ⟨n,hn,hn',hx⟩ := NumberField.exists_nat_le_mulHeight₁ x
  have h2 : n < 2 := by exact_mod_cast hn'.trans_lt h
  have hn1 : n = 1 := by omega
  simpa only [hn1,Nat.cast_one,one_mul] using hx

theorem finitePlace_le_one {x : K} (hx : IsIntegral ℤ x) (v : FinitePlace K) :
    v x ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one K v.maximalIdeal ⟨x,hx⟩

theorem integral_mulHeight_le {x : K} (hx : IsIntegral ℤ x) {B : ℝ} (hB : 1 ≤ B)
    (h : ∀ σ : K →+* ℂ, ‖σ x‖ ≤ B) :
    mulHeight₁ x ≤ B ^ Module.finrank ℚ K := by
  rw [NumberField.mulHeight₁_eq]
  have ht (v : FinitePlace K) : max (v x) 1 = 1 := max_eq_right (finitePlace_le_one hx v)
  simp only [ht, finprod_one, mul_one]
  rw [← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun _ _ => pow_nonneg (zero_le_one.trans (le_max_right _ _)) _)
    (fun v _ => pow_le_pow_left₀ (zero_le_one.trans (le_max_right _ _)) ?_ _)
  exact max_le ((InfinitePlace.le_iff_le x B).mpr h v) hB

theorem integral_logHeight_le {x : K} (hx : IsIntegral ℤ x) {B : ℝ} (hB : 1 ≤ B)
    (h : ∀ σ : K →+* ℂ, ‖σ x‖ ≤ B) :
    logHeight₁ x ≤ Module.finrank ℚ K * Real.log B := by
  rw [logHeight₁_eq_log_mulHeight₁, ← Real.log_pow]
  exact Real.log_le_log (mulHeight₁_pos x) (integral_mulHeight_le hx hB h)

end SEAC.Height
