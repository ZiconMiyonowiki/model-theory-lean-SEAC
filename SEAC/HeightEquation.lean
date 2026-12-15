import SEAC.HeightRoots
import SEAC.HeightGap
import SEAC.HeightDegree

/-!
# Uniform bounds from equations

The size parameter is allowed to be as small as one. A loss of one
power of H+2 suffices for both the element and its inverse.
-/

noncomputable section
namespace SEAC.Height
open Set Polynomial NumberField _root_.Height
open scoped Classical IntermediateField


def Equation (D : ℕ) (H : ℝ) (x : ℂ) : Prop :=
  ∃ p : ℤ[X], p ≠ 0 ∧ p.natDegree ≤ D ∧
    (∀ i, |(p.coeff i : ℝ)| ≤ (H+2)^D) ∧ aeval x p = 0

variable {d D : ℕ} {H : ℝ} {x : ℂ}

theorem Equation.degree (e : Equation d H x) :
    IsAlgebraic ℚ x ∧ (minpoly ℚ x).natDegree ≤ d := by
  obtain ⟨p,hp,hd,_,hx⟩ := e
  obtain ⟨ha,hb⟩ := root_degree hp hx
  exact ⟨ha,hb.trans hd⟩

theorem Equation.conjugate (e : Equation d H x) {y : ℂ}
    (h : IsConjRoot ℚ x y) : Equation d H y := by
  obtain ⟨p,hp,hd,hb,hx⟩ := e
  exact ⟨p,hp,hd,hb,conjugate_root hx h⟩

theorem Equation.inv (e : Equation d H x) (hn : x ≠ 0) : Equation d H x⁻¹ := by
  obtain ⟨p,hp,hd,hb,hx⟩ := e
  refine ⟨p.reverse, mt reverse_eq_zero.mp hp, p.reverse_natDegree_le.trans hd,
    fun i => ?_, reciprocal_root hx hn⟩
  rw [coeff_reverse]
  exact hb _

theorem Equation.controlled (e : Equation d H x) (hH : 1 ≤ H) :
    Controlled ((H + 2)^(d + 1)) x := by
  obtain ⟨p,hp,_,hb,hx⟩ := e
  apply (root_controlled hp hb hx).mono
  rw [pow_succ]
  have hs : 1 ≤ (H+2)^d := one_le_pow₀ (by linarith)
  have ha := mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ H+2 by linarith)
    (zero_le_one.trans hs)
  linarith

theorem equation_log_bound (d : ℕ) (hH : 1 ≤ H) :
    Real.log ((H+2)^(d+1)) ≤ 2 * (d + 1 : ℝ) * (Real.log H + 1) := by
  have hH0 : 0 < H := zero_lt_one.trans_le hH
  have h := Real.log_le_log (show 0 < H+2 by linarith)
    (show H+2 ≤ 3*H by linarith)
  rw [Real.log_mul (by norm_num) hH0.ne'] at h
  have h3 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
  have hu : Real.log (H+2) ≤ 2 * (Real.log H + 1) := by
    linarith [Real.log_nonneg hH]
  rw [Real.log_pow, Nat.cast_add, Nat.cast_one, mul_comm (2 : ℝ), mul_assoc]
  exact mul_le_mul_of_nonneg_left hu (by positivity)

theorem Equation.height (e : Equation d H x) (hH : 1 ≤ H) :
    absLogHeight₁ x ≤ 6 * (d + 1 : ℝ) * (Real.log H + 1) := by
  linarith [(e.controlled hH).absolute_le, equation_log_bound d hH]

variable {ι : Type*} [Fintype ι]

theorem equation_monomial_degree (g : ι → ℂ) (r : ι → ℤ)
    (hg : ∀ i, Equation d H (g i)) :
    IsAlgebraic ℚ (∏ i, g i ^ r i) ∧
      (minpoly ℚ (∏ i, g i ^ r i)).natDegree ≤ d ^ Fintype.card ι :=
  monomial_degree g r (fun i => (hg i).degree.1) (fun i => (hg i).degree.2)

theorem equation_relation_height (hH : 1 ≤ H)
    (g : ι → ℂ) (r : ι → ℤ) (w ζ : ℂ) (m : ℕ)
    (hn : ∀ i, g i ≠ 0) (hg : ∀ i, Equation d H (g i))
    (hw : IsAlgebraic ℚ w) (hz : ∃ n : ℕ, 0 < n ∧ ζ ^ n = 1)
    (he : w ^ m = ζ * ∏ i, g i ^ r i) :
    (m : ℝ) * absLogHeight₁ w ≤ 6 * (d+1 : ℝ) * (Real.log H + 1) *
      ((∑ i, (r i).natAbs : ℕ) : ℝ) := by
  refine (relation_height g r w ζ m (fun i => (hg i).controlled hH)
    (fun i => ((hg i).inv (hn i)).controlled hH) hw hz he).trans ?_
  refine (mul_le_mul_of_nonneg_left (equation_log_bound d hH)
    (show 0 ≤ 3 * ((∑ i, (r i).natAbs : ℕ) : ℝ) by positivity)).trans ?_
  exact le_of_eq (by ring)

def equationGap (D d : ℕ) : ℝ := absoluteGap D / (6 * (d+1 : ℝ))

theorem equationGap_pos (D d : ℕ) : 0 < equationGap D d :=
  div_pos (absoluteGap_pos D) (by positivity)

theorem gap_equation_exact (hH : 1 ≤ H)
    (g : ι → ℂ) (r : ι → ℤ) (w ζ : ℂ) (m : ℕ)
    (hn : ∀ i, g i ≠ 0) (hg : ∀ i, Equation d H (g i))
    (hw0 : w ≠ 0) (hw : IsAlgebraic ℚ w) (hd : (minpoly ℚ w).natDegree ≤ D)
    (hz : ∃ n : ℕ, 0 < n ∧ ζ ^ n = 1) (hm : 0 < m)
    (he : w ^ m = ζ * ∏ i, g i ^ r i)
    (hs : (Real.log H + 1) * ((∑ i, (r i).natAbs : ℕ) : ℝ) < equationGap D d * m) :
    w ^ rootExponent D = 1 := by
  apply absolute_small hw0 hw hd
  apply (mul_lt_mul_iff_right₀ (by exact_mod_cast hm : (0 : ℝ) < m)).mp
  refine lt_of_le_of_lt (equation_relation_height hH g r w ζ m hn hg hw hz he) ?_
  rw [equationGap,div_mul_eq_mul_div] at hs
  have ht := (lt_div_iff₀ (by positivity : 0 < 6 * (d+1 : ℝ))).mp hs
  linarith

theorem gap_equation (D d : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ L : ℕ, 0 < L ∧ ∀ {ι : Type*} [Fintype ι] {H : ℝ},
      1 ≤ H → ∀ (g : ι → ℂ) (r : ι → ℤ) (w ζ : ℂ) (m : ℕ),
      (∀ i, g i ≠ 0) → (∀ i, Equation d H (g i)) →
      w ≠ 0 → IsAlgebraic ℚ w → (minpoly ℚ w).natDegree ≤ D →
      (∃ n : ℕ, 0 < n ∧ ζ ^ n = 1) → 0 < m → w ^ m = ζ * ∏ i, g i ^ r i →
      (Real.log H + 1) * ((∑ i, (r i).natAbs : ℕ) : ℝ) < ε * m →
      w ^ L = 1 := by
  refine ⟨equationGap D d, equationGap_pos D d, rootExponent D, rootExponent_pos D, ?_⟩
  intro ι _ H hH g r w ζ m hn hg hw0 hw hd hz hm he hs
  exact gap_equation_exact hH g r w ζ m hn hg hw0 hw hd hz hm he hs

end SEAC.Height
