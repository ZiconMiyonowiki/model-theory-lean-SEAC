import SEAC.FiniteRankSources
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.MvPolynomial.Monad

/-!
# Projection, rescaling and periods for one equation

Only the three statements in FiniteRankSources enter as literature inputs.
-/

noncomputable section
namespace SEAC.FiniteRank
open MvPolynomial

variable {s t ι : Type} [Fintype s] [Fintype t]

theorem Nondeg.scale {f : s → ℂ} (h : Nondeg f) {b : ℂ} (hb : b ≠ 0) :
    Nondeg (fun i => f i * b) := by
  refine ⟨by rw [← Finset.sum_mul,h.1,zero_mul], fun U hu hn => ?_⟩
  rw [← Finset.sum_mul]
  exact mul_ne_zero (h.2 U hu hn) hb

omit [Fintype t] in
theorem eval_substitute (f : t → ℂ) (g : ι → MvPolynomial t ℂ) (p : MvPolynomial ι ℂ) :
    eval f (bind₁ g p) = eval (fun i => eval f (g i)) p :=
  eval₂Hom_bind₁ (RingHom.id _) _ _ _

theorem phase_sub (a : t → ℂ) (q r : t → ℚ) :
    phase a (q - r) = phase a q - phase a r := by
  simp only [phase,Pi.sub_apply,Rat.cast_sub,sub_mul,Finset.sum_sub_distrib]

def solves (P : s → MvPolynomial t ℂ) (α : s → t → ℂ) (q : t → ℚ) : Prop :=
  Nondeg (fun i => eval (fun j => (q j : ℂ)) (P i) * Complex.exp (phase (α i) q))

def reduced (N : ℕ) (n : t → ℤ) : t → ℚ := fun j => (n j : ℚ) / N

def base (N : ℕ) (a : t → ℂ) : t → ℂ := fun j => Complex.exp (a j / N)

theorem character_base (N : ℕ) (a : t → ℂ) (n : t → ℤ) :
    character (base N a) n = Complex.exp (phase a (reduced N n)) := by
  unfold character phase
  rw [Complex.exp_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [base,← Complex.exp_int_mul,reduced,Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast]
  congr 1
  ring

omit [Fintype t] in
theorem reduced_sub (N : ℕ) (m n : t → ℤ) :
    reduced N (m-n) = reduced N m - reduced N n := by
  ext j
  simp [reduced,sub_div]

omit [Fintype t] in
theorem reduced_mul {N : ℕ} (hN : 0 < N) (n : t → ℤ) (j : t) :
    (N : ℚ) * reduced N n j = n j := by
  exact mul_div_cancel₀ _ (by exact_mod_cast hN.ne' : (N : ℚ) ≠ 0)

omit [Fintype s] in
theorem periodic_difference {α : s → t → ℂ} {N : ℕ} {n : t → ℤ}
    (h : periods (fun i => base N (α i)) n) (i k : s) :
    Complex.exp (phase (α i) (reduced N n)) = Complex.exp (phase (α k) (reduced N n)) := by
  simpa only [character_base] using h i k

variable [Nonempty s] [Nonempty t]

/-- Only the displacement from the common-phase subspace is integral after scaling. -/
theorem projected (g : Gunaydin) (P : s → MvPolynomial t ℂ) (α : s → t → ℂ) :
    ∃ N : ℕ, 0 < N ∧ ∀ q, solves P α q →
      ∃ n : t → ℤ, q - reduced N n ∈ common α := by
  obtain ⟨W,hW⟩ := (common α).exists_isCompl
  let π := W.projection (common α) hW.symm
  obtain ⟨N,hN,h⟩ := g P α W hW
  refine ⟨N,hN,fun q hq => ?_⟩
  choose n hn using h q hq
  have he : reduced N n = π q := by
    funext j
    exact mul_left_cancel₀ (by exact_mod_cast hN.ne' : (N : ℚ) ≠ 0)
      ((reduced_mul hN n j).trans (hn j).symm)
  exact ⟨n,he.symm ▸ Submodule.sub_projection_mem hW.symm q⟩

end SEAC.FiniteRank
