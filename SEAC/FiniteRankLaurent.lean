import SEAC.FiniteRankEquation

/-!
# Consequences of Laurent's bounds for scaled rational arguments
-/

noncomputable section
namespace SEAC.FiniteRank
open MvPolynomial

variable {s t : Type} [Fintype s] [Fintype t]

def ratio (a b : t → ℂ) (q : t → ℚ) : ℂ := Complex.exp (phase a q - phase b q)

theorem ratio_eq {a b : t → ℂ} {q r : t → ℚ}
    (h : Complex.exp (phase a (q-r)) = Complex.exp (phase b (q-r))) :
    ratio a b q = ratio a b r := by
  unfold ratio
  rw [show phase a q - phase b q =
    phase a (q-r) - phase b (q-r) + (phase a r - phase b r) by
      rw [phase_sub,phase_sub]; ring,Complex.exp_add,Complex.exp_sub,h,
      div_self (Complex.exp_ne_zero _),one_mul]

variable [Nonempty s] [Nonempty t]

theorem constant_levels (g : Gunaydin) (l : LaurentI) (c : s → ℂ)
    (α : s → t → ℂ) (i k : s) :
    ∃ T : Finset ℂ, ∀ q : t → ℚ,
      Nondeg (fun j => c j * Complex.exp (phase (α j) q)) → ratio (α i) (α k) q ∈ T := by
  classical
  obtain ⟨N,_,hp⟩ := projected g (fun j => C (c j)) α
  obtain ⟨F,hF⟩ := l c (fun j => base N (α j)) (fun _ _ => Complex.exp_ne_zero _)
  refine ⟨F.image (fun m => ratio (α i) (α k) (reduced N m)),fun q hq => ?_⟩
  obtain ⟨n,hn⟩ := hp q (by simpa only [solves,eval_C] using hq)
  have h : Nondeg (fun j => c j * character (base N (α j)) n) := by
    have h' := hq.scale (Complex.exp_ne_zero (-phase (α i) (q - reduced N n)))
    convert h' using 1
    funext j
    rw [character_base,mul_assoc,← Complex.exp_add,hn i j,phase_sub]
    congr 2
    ring
  obtain ⟨m,hm,he⟩ := (hF n).mp h
  refine Finset.mem_image.mpr ⟨m,hm,Eq.symm ?_⟩
  refine (ratio_eq (congrArg Complex.exp (hn i k))).trans (ratio_eq ?_)
  rw [← reduced_sub]
  exact periodic_difference he i k

/-- Use a fresh integral period for each single equation. The constants are
chosen after the rescaling factor N, before the integer argument. -/
theorem scaled_bound (l : LaurentII) (P : s → MvPolynomial t ℂ)
    (α : s → t → ℂ) (N : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : t → ℤ, solves P α (reduced N n) →
      ∃ m : t → ℤ, periods (fun i => base N (α i)) m ∧
        ‖n - m‖ ≤ B * (1 + Real.log (‖n‖ + 2)) := by
  let Q := fun i => bind₁ (fun j : t => X j * C ((N : ℂ)⁻¹)) (P i)
  obtain ⟨a,b,h⟩ := l Q (fun i => base N (α i)) (fun _ _ => Complex.exp_ne_zero _)
  refine ⟨|a| + |b|,by positivity,fun n hn => ?_⟩
  have hg : 0 ≤ Real.log (‖n‖ + 2) := Real.log_nonneg (by linarith [norm_nonneg n])
  by_cases hz : n = 0
  · refine ⟨0,by simp [periods,character],?_⟩
    rw [hz,sub_self,norm_zero]
    positivity
  have hs : Nondeg (fun i => eval (fun j => (n j : ℂ)) (Q i) *
      character (base N (α i)) n) := by
    simpa only [Q,eval_substitute,map_mul,eval_X,eval_C,character_base,solves,
      reduced,Rat.cast_mul,Rat.cast_inv,Rat.cast_intCast,Rat.cast_natCast,div_eq_mul_inv] using hn
  obtain ⟨m,hm,he⟩ := h n hz hs
  refine ⟨m,hm,he.le.trans ?_⟩
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hz
  have h1 : 1 ≤ ‖n‖ := by
    apply le_trans _ (norm_le_pi_norm n j)
    rw [Int.norm_eq_abs]
    exact_mod_cast Int.one_le_abs (show n j ≠ 0 from hj)
  have hl := Real.log_le_log (by linarith : 0 < ‖n‖) (by linarith : ‖n‖ ≤ ‖n‖ + 2)
  calc
    _ ≤ |a| * Real.log (‖n‖ + 2) + |b| :=
      add_le_add (mul_le_mul (le_abs_self a) hl (Real.log_nonneg h1) (abs_nonneg _))
        (le_abs_self _)
    _ ≤ _ := by nlinarith [abs_nonneg a,mul_nonneg (abs_nonneg b) hg]

end SEAC.FiniteRank
