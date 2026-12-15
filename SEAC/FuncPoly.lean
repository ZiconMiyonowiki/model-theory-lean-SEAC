import SEAC.FuncClosure
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! Moving between bounded lists of coefficients and algebraic equations. -/

open Polynomial
noncomputable section
namespace SEAC.Func

variable {R E : Type} [CommRing R] [Field E] [Algebra R E] {d : ℕ}

def arrayPoly (a : Fin d → R) : R[X] := ∑ i, C (a i) * X ^ (i : ℕ)

lemma arrayPoly_coeff (a : Fin d → R) (i : Fin d) :
    (arrayPoly a).coeff i.val = a i := by
  rw [arrayPoly, finsetSum_coeff, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [(Fin.val_ne_of_ne hji).symm]
  · simp

lemma arrayPoly_coeff_of_le (a : Fin d → R) {j : ℕ} (hj : d ≤ j) :
    (arrayPoly a).coeff j = 0 := by
  rw [arrayPoly, finsetSum_coeff]
  refine Finset.sum_eq_zero fun i _ => ?_
  simp [(i.isLt.trans_le hj).ne']

lemma arrayPoly_degree [Nontrivial R] (a : Fin d → R) : (arrayPoly a).natDegree ≤ d := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; exact i.isLt.le)

lemma arrayPoly_ne_zero {a : Fin d → R} (h : ∃ i, a i ≠ 0) : arrayPoly a ≠ 0 := by
  obtain ⟨i, hi⟩ := h
  exact fun h0 => hi (by rw [← arrayPoly_coeff a i, h0, coeff_zero])

lemma aeval_arrayPoly (a : Fin d → R) (x : E) :
    (arrayPoly a).aeval x = ∑ i, algebraMap R E (a i) * x ^ i.val := by
  simp [arrayPoly]

lemma extract {x : E} (h : IsAlgebraic R x) :
    ∃ d : ℕ, ∃ a : Fin d → R, (∃ i, a i ≠ 0) ∧
      ∑ i, algebraMap R E (a i) * x ^ i.val = 0 := by
  obtain ⟨p, hp, hx⟩ := h
  refine ⟨p.natDegree + 1, fun i => p.coeff i.val, ⟨⟨p.natDegree, Nat.lt_succ_self _⟩,
    leadingCoeff_ne_zero.mpr hp⟩, ?_⟩
  rw [aeval_def, eval₂_eq_sum_range, ← Fin.sum_univ_eq_sum_range] at hx
  exact hx

lemma ac_of_array {K : Subfield E} {a : Fin d → E} {x : E}
    (ha : ∀ i, a i ∈ K) (hn : ∃ i, a i ≠ 0) (hz : ∑ i, a i * x ^ i.val = 0) :
    x ∈ ac K := by
  let b : Fin d → K := fun i => ⟨a i, ha i⟩
  obtain ⟨i, hi⟩ := hn
  refine mem_ac.mpr ⟨arrayPoly b, arrayPoly_ne_zero ⟨i, fun h => hi (congrArg Subtype.val h)⟩, ?_⟩
  rw [aeval_arrayPoly]
  exact hz

end SEAC.Func
