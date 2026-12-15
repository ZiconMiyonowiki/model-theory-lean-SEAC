import SEAC.FiniteRankComplex
import SEAC.FiniteRankCosets

/-!
# The real-radius estimate of Article 102, §1
-/

noncomputable section
namespace SEAC.FiniteRank
open Geo MvPolynomial

theorem logSize_ceil (R : ℝ) (hR : 2 ≤ R) :
    (1 : ℝ) + logSize ⌈R⌉₊ ≤ (2 + Real.log 3) * (1 + Real.log R) := by
  have h0 : 0 ≤ R := by linarith
  have h1 := Real.log_nonneg (show 1 ≤ R by linarith)
  have h2 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)
  have hr : (⌈R⌉₊ : ℝ) + 2 ≤ 3 * R := by linarith [Nat.ceil_lt_add_one h0]
  have hl := Real.log_le_log (by positivity : 0 < (⌈R⌉₊ : ℝ) + 2) hr
  rw [Real.log_mul (by norm_num) (by linarith)] at hl
  have h3 : 0 ≤ Real.log ((⌈R⌉₊ : ℝ) + 2) := Real.log_nonneg (by
    linarith [Nat.cast_nonneg (α := ℝ) ⌈R⌉₊])
  unfold logSize
  linarith [Nat.ceil_lt_add_one h3,mul_nonneg h2 h1]

theorem Polylog.real_bound {f : ℕ → ℕ} (h : Polylog f) :
    ∃ (C : ℝ) (e : ℕ), 0 < C ∧ ∀ R : ℝ, 2 ≤ R →
      (f ⌈R⌉₊ : ℝ) ≤ C * (1 + Real.log R) ^ e := by
  obtain ⟨c,e,hc⟩ := h
  have h2 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)
  refine ⟨(c+1) * (2 + Real.log 3) ^ e,e,by positivity,fun R hR => ?_⟩
  calc
    _ ≤ (c : ℝ) * (1 + (logSize ⌈R⌉₊ : ℝ)) ^ e := by exact_mod_cast hc ⌈R⌉₊
    _ ≤ ((c : ℝ) + 1) * ((2 + Real.log 3) * (1 + Real.log R)) ^ e :=
      mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) (logSize_ceil R hR) _)
        (by positivity) (by positivity)
    _ = _ := by rw [mul_pow,mul_assoc]

variable {ι : Type} [Fintype ι] [Nonempty ι] {K : Flag.Base}
  {x y : ι → ℂ} {A : Submodule ℚ ℂ}

/-- A fixed principal open of the original K-locus. Both branches have
the same open before the radius is quantified. A K-conjugate certifies
nonemptiness. There is no incidence assumption between A and K. -/
theorem article102 (g : Gunaydin) (l₂ : LaurentII)
    (hK : Flag.FiniteBase K) (hA : GoodSpace A) (hy : ∀ i, y i ≠ 0)
    (hf : Flag.Free K x y) (hs : Flag.Strict K x y)
    (hd : Flag.dim K x y ⊤ = Fintype.card ι) :
    ∃ (P : ComplexEqn ι) (σ : ℂ ≃+* ℂ),
      Flag.Fixes σ K ∧ models K x y (σ ∘ x) (σ ∘ y) ∧
      eval (Sum.elim (σ ∘ x) (σ ∘ y)) P ≠ 0 ∧
      (Flag.adim K y < Fintype.card ι → ∀ z, models K x y z (Complex.exp ∘ z) →
        (∀ i, z i ∈ A) → eval (Sum.elim z (Complex.exp ∘ z)) P = 0) ∧
      ∃ (C : ℝ) (e : ℕ) (T : ℝ → Finset (ι → ℂ)), 0 < C ∧ ∀ R : ℝ, 2 ≤ R →
        ((T R).card : ℝ) ≤ C * (1 + Real.log R) ^ e ∧
        ∀ z, models K x y z (Complex.exp ∘ z) →
          eval (Sum.elim z (Complex.exp ∘ z)) P ≠ 0 →
          (∀ i, z i ∈ A) → ‖z‖ ≤ R → z ∈ T R := by
  by_cases hi : AlgebraicIndependent K y
  · obtain ⟨P,T,hP,hT,h⟩ := dominant g l₂ hK hA hy hf hs hd hi
    obtain ⟨C,e,hC,hb⟩ := hT.real_bound
    let σ := RingEquiv.refl ℂ
    have hσ : Flag.Fixes σ K := fun _ _ => rfl
    refine ⟨complexify P,σ,hσ,hσ.satisfies x y,?_,?_,C,e,fun R => T ⌈R⌉₊,hC,
      fun R hR => ⟨hb _ hR,fun z hz ho ha hr => ?_⟩⟩
    · rw [complexify_eval]
      exact hP
    · exact fun hl => (hl.ne (dimension_of_independent hi)).elim
    · rw [complexify_eval] at ho
      exact h _ z ⟨hz,ho⟩ ha (hr.trans (Nat.le_ceil _))
  · obtain ⟨P,σ,hσ,hP,h⟩ := dependent_complex g (laurentI_of_II l₂) hA hy hf hi
    exact ⟨P,σ,hσ,hσ.satisfies x y,hP,fun _ => h,1,0,fun _ => ∅,one_pos,
      fun _ _ => ⟨by simp,fun z hz ho ha _ => (ho (h z hz ha)).elim⟩⟩

end SEAC.FiniteRank
