import SEAC.DomAlgebra

/-!
# Uniform polynomial bounds on the fibres of a separating projection
-/
noncomputable section
namespace SEAC.Dom
open Filter Topology Set EAC21 MvPolynomial
open scoped Classical BigOperators
variable {ι σ : Type} [Fintype ι] [Fintype σ]

open EAC21.Separating
section Order

variable {X : Type} {T : ℝ → Set X} {E : Type} [NormedAddCommGroup E]

/-- A power bound, uniform on a family of sets at scale `R ≥ 2`. -/
def PowBound (T : ℝ → Set X) (f : X → E) : Prop :=
  ∃ d : ℕ, ∀ R : ℝ, 2 ≤ R → ∀ x ∈ T R, ‖f x‖ ≤ R ^ d

namespace PowBound

theorem const (T : ℝ → Set X) (c : E) : PowBound T (fun _ => c) := by
  obtain ⟨d,hd⟩ := pow_unbounded_of_one_lt ‖c‖ (show (1 : ℝ) < 2 by norm_num)
  exact ⟨d, fun _ hR _ _ => hd.le.trans (pow_le_pow_left₀ (by norm_num) hR d)⟩

theorem congr {f g : X → E} (hf : PowBound T f) (h : ∀ R, 2 ≤ R → ∀ x ∈ T R, f x = g x) :
    PowBound T g := by
  obtain ⟨d,hd⟩ := hf
  refine ⟨d,fun R hR x hx => ?_⟩
  rw [← h R hR x hx]
  exact hd R hR x hx

theorem norm {f : X → E} (hf : PowBound T f) : PowBound T (fun x => ‖f x‖) := by
  obtain ⟨d,hd⟩ := hf
  exact ⟨d,fun R hR x hx => by simpa only [norm_norm] using hd R hR x hx⟩

theorem add {f g : X → E} (hf : PowBound T f) (hg : PowBound T g) :
    PowBound T (fun x => f x + g x) := by
  obtain ⟨d,hd⟩ := hf
  obtain ⟨e,he⟩ := hg
  refine ⟨max d e + 1,fun R hR x hx => ?_⟩
  have h1 : 1 ≤ R := by linarith
  have h0 : 0 ≤ R := by linarith
  have hu := (hd R hR x hx).trans (pow_le_pow_right₀ h1 (le_max_left d e))
  have hv := (he R hR x hx).trans (pow_le_pow_right₀ h1 (le_max_right d e))
  refine (norm_add_le _ _).trans ((add_le_add hu hv).trans ?_)
  rw [← mul_two, pow_succ]
  exact mul_le_mul_of_nonneg_left hR (pow_nonneg h0 _)

theorem mul {K : Type} [NormedRing K] {f g : X → K} (hf : PowBound T f) (hg : PowBound T g) :
    PowBound T (fun x => f x * g x) := by
  obtain ⟨d,hd⟩ := hf
  obtain ⟨e,he⟩ := hg
  refine ⟨d + e,fun R hR x hx => ?_⟩
  rw [pow_add]
  exact (norm_mul_le _ _).trans (mul_le_mul (hd R hR x hx) (he R hR x hx) (norm_nonneg _)
    (pow_nonneg (by linarith) _))

theorem sum {κ : Type} (s : Finset κ) (f : κ → X → E) (h : ∀ i ∈ s, PowBound T (f i)) :
    PowBound T (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using const T (0 : E)
  | @insert a s hne ih =>
    simp only [Finset.sum_insert hne]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem poly {κ : Type} (f : X → Aff κ) (hf : ∀ i : κ, PowBound T (fun x => f x i))
    (P : MvPolynomial κ ℂ) : PowBound T (fun x => eval (f x) P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact const T _
  | add P Q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X P i hp => simp only [map_mul, eval_X]; exact hp.mul (hf i)

theorem pi {κ : Type} [Fintype κ] {f : X → Aff κ} (h : ∀ i, PowBound T (fun x => f x i)) :
    PowBound T f := by
  choose d hd using h
  refine ⟨∑ i, d i,fun R hR x hx => (pi_norm_le_iff_of_nonneg (pow_nonneg (by linarith) _)).mpr ?_⟩
  intro i
  exact (hd i R hR x hx).trans (pow_le_pow_right₀ (by linarith)
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)))

end PowBound
end Order


/-- Cauchy's root bound in a form that works with a degree that varies
between coordinates. The constant-equation case follows as well. -/
theorem root_norm_le (d : ℕ) (c : ℕ → ℂ) (z : ℂ) (hc : c d ≠ 0)
    (hz : ∑ j ∈ Finset.range (d + 1), c j * z ^ j = 0) :
    ‖z‖ ≤ 1 + (∑ j ∈ Finset.range d, ‖c j‖) * ‖(c d)⁻¹‖ := by
  have hsum : 0 ≤ (∑ j ∈ Finset.range d, ‖c j‖) := Finset.sum_nonneg fun _ _ => norm_nonneg _
  by_cases h : ‖z‖ ≤ 1
  · exact h.trans (le_add_of_nonneg_right (mul_nonneg hsum (norm_nonneg _)))
  have h1 : 1 < ‖z‖ := lt_of_not_ge h
  have h0 : 0 < ‖z‖ := zero_lt_one.trans h1
  rw [Finset.sum_range_succ, add_eq_zero_iff_eq_neg] at hz
  have ht : ‖c d‖ * ‖z‖ ^ d ≤ ∑ j ∈ Finset.range d, ‖c j‖ * ‖z‖ ^ j := by
    have he := norm_sum_le (Finset.range d) (fun j => c j * z ^ j)
    simpa only [hz, norm_neg, norm_mul, norm_pow] using he
  have he : ‖z‖ * ‖c d‖ ≤ ∑ j ∈ Finset.range d, ‖c j‖ := by
    apply le_of_mul_le_mul_right _ (pow_pos h0 d)
    rw [mul_comm ‖z‖, mul_assoc, mul_comm ‖z‖ (_ ^ d), ← mul_assoc]
    calc
      _ ≤ (∑ j ∈ Finset.range d, ‖c j‖ * ‖z‖ ^ j) * ‖z‖ := by
        exact mul_le_mul_of_nonneg_right ht h0.le
      _ ≤ _ := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_le_sum fun j hj => ?_
        rw [mul_assoc, ← pow_succ]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1.le
          (Finset.mem_range.mp hj)) (norm_nonneg _)
  rw [norm_inv, ← div_eq_mul_inv]
  exact ((le_div_iff₀ (norm_pos_iff.mpr hc)).mpr he).trans (le_add_of_nonneg_left zero_le_one)

theorem PowBound.root {X : Type} {T : ℝ → Set X} {c : ℕ → X → ℂ} {z : X → ℂ} (d : ℕ)
    (hc : ∀ i, PowBound T (c i)) (hi : PowBound T (fun x => (c d x)⁻¹))
    (hn : ∀ R, 2 ≤ R → ∀ x ∈ T R, c d x ≠ 0)
    (hz : ∀ R, 2 ≤ R → ∀ x ∈ T R,
      ∑ j ∈ Finset.range (d + 1), c j x * z x ^ j = 0) : PowBound T z := by
  have hs := PowBound.sum (Finset.range d) (fun j x => ‖c j x‖) (fun j _ => (hc j).norm)
  obtain ⟨e,he⟩ := (PowBound.const T (1 : ℝ)).add (hs.mul hi.norm)
  refine ⟨e,fun R hR x hx => ?_⟩
  exact (root_norm_le d (fun i => c i x) (z x) (hn R hR x hx) (hz R hR x hx)).trans
    ((le_abs_self _).trans (he R hR x hx))

end SEAC.Dom
