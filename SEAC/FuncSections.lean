import SEAC.FuncInput
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Funext

/-! Extract a finite table of parameter equations from a polynomial identity
on all free coordinates. No fixed evaluation point is singled out. -/

open Polynomial
noncomputable section
namespace SEAC.Func

variable {κ ρ : Type} {d : ℕ}

/-- Polynomials in the free variables, with polynomial coefficients in the
rational parameters. -/
abbrev Charts (κ ρ : Type) := MvPolynomial κ (MvPolynomial ρ ℂ)

def evalQ (q : ρ → ℚ) : MvPolynomial ρ ℂ →+* ℂ :=
  MvPolynomial.eval (fun i => (q i : ℂ))

def evalFree (q : ρ → ℚ) (x : κ → ℂ) : Charts κ ρ →+* ℂ :=
  (MvPolynomial.eval x).comp (MvPolynomial.map (evalQ q))

/-- Taking coefficients in the free variables leaves only the rational
parameters and the last, univariate, variable. -/
def sectionTable (a : Fin d → Charts κ ρ) : Family ρ := by
  classical
  exact (Finset.univ.biUnion (fun j => (a j).support)).image
    (fun r => arrayPoly (fun j => (a j).coeff r))

lemma section_nonzero {q : ρ → ℚ} {x : κ → ℂ} {p : Charts κ ρ}
    (hp : evalFree q x p ≠ 0) :
    ∃ r ∈ p.support, evalQ q (p.coeff r) ≠ 0 := by
  classical
  by_contra! h
  have hz : MvPolynomial.map (evalQ q) p = 0 := by
    ext r
    rw [MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    by_cases hr : r ∈ p.support
    · exact h _ hr
    rw [MvPolynomial.notMem_support_iff.mp hr, map_zero]
  apply hp
  rw [evalFree, RingHom.comp_apply, hz, map_zero]

lemma section_root {a : Fin d → Charts κ ρ} {q : ρ → ℚ} {y : ℂ}
    (hne : ∃ j x, evalFree q x (a j) ≠ 0)
    (he : ∀ x, ∑ i, evalFree q x (a i) * y ^ i.val = 0) :
    IsRootIn (sectionTable a) q y := by
  classical
  obtain ⟨j,x,hj⟩ := hne
  obtain ⟨r,hr,hn⟩ := section_nonzero hj
  let b := fun i => (a i).coeff r
  refine ⟨arrayPoly b, Finset.mem_image.mpr ⟨r, Finset.mem_biUnion.mpr
    ⟨j, Finset.mem_univ j, hr⟩, rfl⟩, ?_, ?_⟩
  · intro hz
    have h := congrArg (fun p : ℂ[X] => p.coeff j.val) hz
    simp only [specialize, coeff_map, arrayPoly_coeff, coeff_zero] at h
    exact hn h
  · have hv : (∑ i : Fin d, MvPolynomial.C (y ^ i.val) *
          MvPolynomial.map (evalQ q) (a i)) = (0 : MvPolynomial κ ℂ) := by
      apply MvPolynomial.funext
      intro u
      simpa only [evalFree, RingHom.comp_apply, map_sum, map_mul, MvPolynomial.eval_C,
        map_zero, mul_comm] using he u
    have hc := congrArg (fun p : MvPolynomial κ ℂ => p.coeff r) hv
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map,
      AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
    simpa only [specialize, b, arrayPoly, Polynomial.map_sum, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, eval_finsetSum,
      eval_mul, eval_C, eval_pow, eval_X, evalQ, mul_comm] using hc

end SEAC.Func
