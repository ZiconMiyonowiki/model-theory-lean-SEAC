import SEAC.FiniteRankBlock

/-!
# Combining different projections and different period approximations

Each equation has its own summand type, rational projection and period.
The only common hypothesis is that all the support differences together
separate rational columns.
-/

noncomputable section
namespace SEAC.FiniteRank
open scoped Classical

variable {ι η J : Type} [Fintype ι] [Nonempty ι] [Fintype η] [Fintype J]
  {A : Submodule ℚ ℂ} {a : η → ℂ}

abbrev Pairs (b : J → Block ι) := Σ j, (b j).Term × (b j).Term

def differences (b : J → Block ι) (p : Pairs b) : ι → ℤ :=
  (b p.1).w p.2.1 - (b p.1).w p.2.2

variable {b : J → Block ι}

theorem joint_den (g : Gunaydin) (ha : Pos.Parameters A a) (hb : Separates (differences b)) :
    ∃ N : ℕ, 0 < N ∧ ∀ q : Index ι η → ℚ, (∀ j, (b j).valid (point a q)) →
      ∃ n : Index ι η → ℤ, q = reduced N n := by
  choose M hM h using fun j => (b j).denominators g ha
  obtain ⟨N,hN,h'⟩ := recover_den hb (∏ j, M j) (Finset.prod_pos (fun j _ => hM j))
  refine ⟨N,hN,fun q hq => ?_⟩
  have hh (p : Index ι η) : ∃ m : ℤ, (N : ℚ) * q p = m := by
    apply h' (column q p.2) _ p.1
    rintro ⟨j,i,k⟩
    exact (h j q (hq j) i k p.2).enlarge (Finset.dvd_prod_of_mem M (Finset.mem_univ j))
  choose n hn using hh
  refine ⟨n,funext fun p => ?_⟩
  exact mul_left_cancel₀ (by exact_mod_cast hN.ne' : (N : ℚ) ≠ 0)
    ((hn p).trans (reduced_mul hN n p).symm)

theorem joint_bound (l : LaurentII) (ha : Pos.Parameters A a) (hb : Separates (differences b))
    {N : ℕ} (hN : 0 < N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : Index ι η → ℤ, (∀ j, (b j).valid (point a (reduced N n))) →
      ∀ i k, ‖n (i,.inl k)‖ ≤ C * (1 + Real.log (‖n‖ + 2)) := by
  choose B hB h using fun j => (b j).estimate l ha hN
  obtain ⟨C,hC,h'⟩ := recover_norm hb (fun p => B p.1 p.2.1 p.2.2)
    (fun p => hB p.1 p.2.1 p.2.2)
  refine ⟨C,hC,fun n hn i k => ?_⟩
  have hg : 0 ≤ Real.log (‖n‖ + 2) := Real.log_nonneg (by linarith [norm_nonneg n])
  rw [← Int.norm_cast_rat]
  exact h' (column (fun p => (n p : ℚ)) (.inl k)) _ (by positivity)
    (fun p => h p.1 n (hn p.1) p.2.1 p.2.2 k) i

end SEAC.FiniteRank
