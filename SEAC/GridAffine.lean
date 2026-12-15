import SEAC.GridBound
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Degrees

/-!
# Degree control for affine rescaling
-/

noncomputable section
namespace SEAC.Grid
open MvPolynomial

variable {ι κ : Type}

theorem degree_substitution (x : ι → MvPolynomial κ ℂ) {d : ℕ}
    (hx : ∀ i, (x i).totalDegree ≤ d) (p : MvPolynomial ι ℂ) :
    (aeval x p).totalDegree ≤ p.totalDegree * d := by
  conv_lhs => rw [p.as_sum,map_sum]
  apply totalDegree_finsetSum_le
  intro s hs
  rw [aeval_monomial]
  apply (totalDegree_mul ..).trans
  rw [show totalDegree (algebraMap ℂ (MvPolynomial κ ℂ) (p.coeff s)) = 0 from totalDegree_C _,
    zero_add,Finsupp.prod]
  apply (totalDegree_finsetProd ..).trans
  apply le_trans _ (Nat.mul_le_mul_right d (le_totalDegree hs))
  rw [Finsupp.sum,Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ =>
    (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hx i))

theorem eval_substitution (x : ι → MvPolynomial κ ℂ) (u : κ → ℂ) (p : MvPolynomial ι ℂ) :
    eval u (aeval x p) = eval (fun i => eval u (x i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C,algebraMap_eq,eval_C,eval_C]
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | mul_X p i hp => rw [map_mul,map_mul,map_mul,aeval_X,eval_X,hp]

def translate (c : ι → ℂ) (s : ℂ) (p : MvPolynomial ι ℂ) : MvPolynomial ι ℂ :=
  aeval (fun i => C (c i) + C s * X i) p

theorem translate_degree (c : ι → ℂ) (s : ℂ) (p : MvPolynomial ι ℂ) :
    (translate c s p).totalDegree ≤ p.totalDegree := by
  refine (degree_substitution _ (d := 1) ?_ p).trans (Nat.mul_one _).le
  intro i
  apply (totalDegree_add ..).trans
  refine max_le (by simp) ((totalDegree_mul ..).trans ?_)
  simp

theorem eval_translate (c : ι → ℂ) (s : ℂ) (p : MvPolynomial ι ℂ) (x : ι → ℂ) :
    eval x (translate c s p) = eval (fun i => c i + s * x i) p := by
  simp only [translate,eval_substitution,map_add,eval_C,map_mul,eval_X]

theorem translate_ne_zero (c : ι → ℂ) {s : ℂ} (hs : s ≠ 0)
    {p : MvPolynomial ι ℂ} (hp : p ≠ 0) : translate c s p ≠ 0 := by
  intro he
  apply hp
  apply MvPolynomial.funext
  intro x
  let u := fun i => (x i - c i) / s
  have hu : (fun i => c i + s * u i) = x := by
    funext i
    dsimp [u]
    rw [mul_div_cancel₀ _ hs,add_sub_cancel]
  have ht := eval_translate c s p u
  rw [he,map_zero,hu] at ht
  rw [map_zero]
  exact ht.symm

end SEAC.Grid
