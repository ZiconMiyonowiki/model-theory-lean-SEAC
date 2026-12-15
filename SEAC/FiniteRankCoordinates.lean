import SEAC.FiniteRankLinear
import SEAC.FiniteRankLaurent
import SEAC.PeriodBasis

/-!
# Coordinates in a basis ending with the exponential period
-/

noncomputable section
namespace SEAC.FiniteRank
open MvPolynomial

variable {ι η : Type} [Fintype ι] [Fintype η] {A : Submodule ℚ ℂ} {a : η → ℂ}

abbrev Index (ι η : Type) := ι × (η ⊕ Unit)

def coeffs (a : η → ℂ) : η ⊕ Unit → ℂ := Sum.elim a (fun _ => Rel.tau)

def point (a : η → ℂ) (q : Index ι η → ℚ) (i : ι) : ℂ :=
  phase (coeffs a) fun k => q (i,k)

def column (q : Index ι η → ℚ) (k : η ⊕ Unit) : ι → ℚ := fun i => q (i,k)

def weights (a : η → ℂ) (m : ι → ℤ) (p : Index ι η) : ℂ := (m p.1 : ℂ) * coeffs a p.2

theorem split_phase (a : η → ℂ) (v : η ⊕ Unit → ℚ) :
    phase (coeffs a) v = Pos.dot a (v ∘ Sum.inl) + v (.inr ()) • Rel.tau := by
  simp [phase,Fintype.sum_sum_type,Pos.dot,coeffs,Rat.smul_def]

omit [Fintype ι] in
theorem exists_coords (ha : Pos.Parameters A a) (z : ι → ℂ) (hz : ∀ i, z i ∈ A) :
    ∃ q : Index ι η → ℚ, point a q = z := by
  choose q r h using fun i => ha.express (z i) (hz i)
  refine ⟨fun p => Sum.elim (q p.1) (fun _ => r p.1) p.2,funext fun i => ?_⟩
  rw [point,split_phase]
  exact (h i).symm

theorem weights_eq (a : η → ℂ) (m : ι → ℤ) (q : Index ι η → ℚ) :
    phase (weights a m) q = Flag.rowAdd (point a q) m := by
  simp only [phase,Fintype.sum_prod_type,weights,Flag.rowAdd,point,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem weights_column (a : η → ℂ) (m : ι → ℤ) (q : Index ι η → ℚ) :
    phase (weights a m) q = phase (coeffs a) (fun k => row m (column q k)) := by
  simp only [phase,Fintype.sum_prod_type,weights,row,column,Rat.cast_sum,Rat.cast_mul,
    Rat.cast_intCast,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun i _ => ?_))
  ring

theorem weights_sub (a : η → ℂ) (m n : ι → ℤ) (q : Index ι η → ℚ) :
    phase (weights a (m-n)) q = phase (weights a m) q - phase (weights a n) q := by
  simp only [weights_eq,Flag.rowAdd,Pi.sub_apply,Int.cast_sub,sub_mul,Finset.sum_sub_distrib]

theorem same_weight (ha : Pos.Parameters A a) {m n : ι → ℤ} {q : Index ι η → ℚ}
    (h : phase (weights a m) q = phase (weights a n) q) (k : η ⊕ Unit) :
    row (m-n) (column q k) = 0 := by
  rw [← sub_eq_zero,← weights_sub,weights_column,split_phase] at h
  obtain ⟨h₁,h₂⟩ := Pos.dot_unique ha.ind h
  cases k with
  | inl j => exact congrFun h₁ j
  | inr u => exact h₂

theorem periodic_weight (ha : Pos.Parameters A a) {m n : ι → ℤ} {q : Index ι η → ℚ}
    (h : Complex.exp (phase (weights a m) q) = Complex.exp (phase (weights a n) q)) (j : η) :
    row (m-n) (column q (.inl j)) = 0 := by
  obtain ⟨k,hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have ht : phase (weights a (m-n)) q = (k : ℚ) • Rel.tau := by
    rw [weights_sub,hk,add_sub_cancel_left,Rat.smul_def,Rat.cast_intCast]
    rfl
  rw [weights_column,split_phase] at ht
  have he : (k : ℚ) • Rel.tau = Pos.dot a (0 : η → ℚ) + (k : ℚ) • Rel.tau := by
    simp [Pos.dot]
  exact congrFun (Pos.dot_eq_iff ha.ind (ht.trans he)).1 j

end SEAC.FiniteRank
