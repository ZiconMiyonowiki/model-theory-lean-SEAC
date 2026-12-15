import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Denominators and all complex conjugates

The bound is closed under multiplication, even for elements taken from
different number fields. We use simultaneous conjugation inside the
algebraic closure of the rationals in the complex numbers.
-/

noncomputable section
namespace SEAC.Height
open Set Polynomial
open scoped Classical

def Controlled (H : ℝ) (x : ℂ) : Prop :=
  (∃ N : ℕ, 0 < N ∧ (N : ℝ) ≤ H ∧ IsIntegral ℤ ((N : ℂ) * x)) ∧
  ∀ y : ℂ, IsConjRoot ℚ x y → ‖y‖ ≤ H

abbrev AlgC := algebraicClosure ℚ ℂ

variable {H B : ℝ} {x y : ℂ}

theorem Controlled.one_le (h : Controlled H x) : 1 ≤ H := by
  obtain ⟨n,hn,hb,_⟩ := h.1
  exact le_trans (show (1 : ℝ) ≤ n by exact_mod_cast hn) hb

theorem Controlled.mono (h : Controlled H x) (hB : H ≤ B) : Controlled B x := by
  obtain ⟨n,hn,hb,hi⟩ := h.1
  exact ⟨⟨n,hn,hb.trans hB,hi⟩, fun a ha => (h.2 a ha).trans hB⟩

theorem Controlled.mem_algC (h : Controlled H x) : x ∈ AlgC := by
  obtain ⟨n,hn,_,hi⟩ := h.1
  have hm : (n : ℂ) * x ∈ AlgC := mem_algebraicClosure_iff.mpr
    (show IsIntegral ℚ ((n : ℂ) * x) from hi.tower_top).isAlgebraic
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [← mul_div_cancel_left₀ x hn']
  exact div_mem hm (natCast_mem _ _)

theorem Controlled.algebraic (h : Controlled H x) : IsAlgebraic ℚ x :=
  mem_algebraicClosure_iff.mp h.mem_algC

theorem realize_conjugate (z : AlgC) (hy : IsConjRoot ℚ z.val y) :
    ∃ σ : AlgC ≃ₐ[ℚ] AlgC, (σ z).val = y := by
  have hz : IsAlgebraic ℚ z.val := mem_algebraicClosure_iff.mp z.property
  have hy' : IsIntegral ℚ y := minpoly.ne_zero_iff.mp
    (hy ▸ minpoly.ne_zero hz.isIntegral)
  let w : AlgC := ⟨y, mem_algebraicClosure_iff.mpr hy'.isAlgebraic⟩
  have he : IsConjRoot ℚ z w := (isConjRoot_algHom_iff AlgC.val).mp hy
  obtain ⟨σ,hσ⟩ := he.symm.exists_algEquiv
  exact ⟨σ, congrArg Subtype.val hσ⟩

theorem conjugate_mul (hx : x ∈ AlgC) (hy : y ∈ AlgC) {z : ℂ}
    (hz : IsConjRoot ℚ (x*y) z) :
    ∃ a b : ℂ, IsConjRoot ℚ x a ∧ IsConjRoot ℚ y b ∧ z = a*b := by
  let X : AlgC := ⟨x,hx⟩
  let Y : AlgC := ⟨y,hy⟩
  obtain ⟨σ,hσ⟩ := realize_conjugate (X*Y) hz
  have hc (t : AlgC) : IsConjRoot ℚ (AlgC.val t) (AlgC.val (σ t)) :=
    (isConjRoot_algHom_iff AlgC.val).mpr (isConjRoot_of_algEquiv t σ)
  refine ⟨(σ X).val,(σ Y).val,hc X,hc Y,?_⟩
  rw [← hσ,map_mul]
  rfl

theorem Controlled.mul (hx : Controlled H x) (hy : Controlled B y) :
    Controlled (H*B) (x*y) := by
  obtain ⟨n,hn,hnb,hi⟩ := hx.1
  obtain ⟨m,hm,hmb,hj⟩ := hy.1
  refine ⟨⟨n*m,Nat.mul_pos hn hm,?_,?_⟩,?_⟩
  · rw [Nat.cast_mul]
    exact mul_le_mul hnb hmb (Nat.cast_nonneg _) (zero_le_one.trans hx.one_le)
  · rw [Nat.cast_mul, mul_mul_mul_comm]
    exact hi.mul hj
  · intro z hz
    obtain ⟨a,b,ha,hb,rfl⟩ := conjugate_mul hx.mem_algC hy.mem_algC hz
    rw [norm_mul]
    exact mul_le_mul (hx.2 a ha) (hy.2 b hb) (norm_nonneg _) (zero_le_one.trans hx.one_le)

theorem controlled_torsion {n : ℕ} (hn : 0 < n) (he : x ^ n = 1) : Controlled 1 x := by
  have hi : IsIntegral ℤ x := IsIntegral.of_pow hn (by rw [he]; exact isIntegral_one)
  have ha : IsAlgebraic ℚ x := (show IsIntegral ℚ x from hi.tower_top).isAlgebraic
  refine ⟨⟨1, Nat.one_pos, by simp, by simpa using hi⟩,?_⟩
  intro y hy
  let z : AlgC := ⟨x,mem_algebraicClosure_iff.mpr ha⟩
  obtain ⟨σ,hσ⟩ := realize_conjugate z hy
  have hz : z ^ n = 1 := by apply Subtype.ext; exact he
  have hy' : y ^ n = 1 := by
    rw [← hσ]
    change AlgC.val (σ z) ^ n = 1
    rw [← map_pow, ← map_pow, hz, map_one, map_one]
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) zero_le_one hn.ne').mp
  rw [← norm_pow,hy',norm_one,one_pow]

theorem controlled_one : Controlled 1 1 := controlled_torsion Nat.one_pos (one_pow 1)

end SEAC.Height
