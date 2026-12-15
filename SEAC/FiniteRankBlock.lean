import SEAC.FiniteRankCoordinates

/-!
# A finite support with polynomial coefficients
-/

noncomputable section
namespace SEAC.FiniteRank
open MvPolynomial

structure Block (ι : Type) where
  Term : Type
  finite : Fintype Term
  nonempty : Nonempty Term
  w : Term → ι → ℤ
  P : Term → MvPolynomial ι ℂ

attribute [instance] Block.finite Block.nonempty

variable {ι η : Type} [Fintype ι] [Fintype η] {A : Submodule ℚ ℂ} {a : η → ℂ}

def pointPoly (a : η → ℂ) (i : ι) : MvPolynomial (Index ι η) ℂ :=
  ∑ k, X (i,k) * C (coeffs a k)

omit [Fintype ι] in
theorem eval_pointPoly (a : η → ℂ) (q : Index ι η → ℚ) (i : ι) :
    eval (fun j => (q j : ℂ)) (pointPoly a i) = point a q i := by
  simp [pointPoly,map_sum,point,phase]

namespace Block
variable (b : Block ι)

def valid (z : ι → ℂ) : Prop :=
  Nondeg (fun i => eval z (b.P i) * Complex.exp (Flag.rowAdd z (b.w i)))

def polynomials (a : η → ℂ) : b.Term → MvPolynomial (Index ι η) ℂ :=
  fun i => bind₁ (pointPoly a) (b.P i)

def phases (a : η → ℂ) : b.Term → Index ι η → ℂ := fun i => weights a (b.w i)

theorem valid_iff (a : η → ℂ) (q : Index ι η → ℚ) :
    b.valid (point a q) ↔ solves (b.polynomials a) (b.phases a) q := by
  simp only [solves,polynomials,eval_substitute,eval_pointPoly,phases,weights_eq,valid]

variable [Nonempty ι]

theorem denominators (g : Gunaydin) (ha : Pos.Parameters A a) :
    ∃ N : ℕ, 0 < N ∧ ∀ q : Index ι η → ℚ, b.valid (point a q) →
      ∀ i j k, Clear N (row (b.w i - b.w j) (column q k)) := by
  obtain ⟨N,hN,h⟩ := projected g (b.polynomials a) (b.phases a)
  refine ⟨N,hN,fun q hq i j k => ?_⟩
  obtain ⟨n,hn⟩ := h q ((b.valid_iff a q).mp hq)
  have he := same_weight ha (m := b.w i) (n := b.w j) (q := q - reduced N n) (hn i j) k
  have hr : row (b.w i - b.w j) (column q k) =
      row (b.w i - b.w j) (column (reduced N n) k) := by
    rw [← sub_eq_zero]
    simpa only [column,row,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib] using he
  rw [hr]
  exact row_clear _ (fun l => ⟨_,reduced_mul hN n (l,k)⟩)

theorem estimate (l : LaurentII) (ha : Pos.Parameters A a) {N : ℕ} (hN : 0 < N) :
    ∃ B : b.Term → b.Term → ℝ, (∀ i j, 0 ≤ B i j) ∧
      ∀ n : Index ι η → ℤ, b.valid (point a (reduced N n)) →
        ∀ i j k, ‖row (b.w i - b.w j) (column (fun p => (n p : ℚ)) (.inl k))‖ ≤
          B i j * (1 + Real.log (‖n‖ + 2)) := by
  obtain ⟨C,hC,h⟩ := scaled_bound l (b.polynomials a) (b.phases a) N
  refine ⟨fun i j => (∑ u, ‖((b.w i - b.w j) u : ℚ)‖) * C,
    fun _ _ => mul_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) hC,
    fun n hn i j k => ?_⟩
  obtain ⟨m,hm,hb⟩ := h n ((b.valid_iff a _).mp hn)
  let w := b.w i - b.w j
  have he : row w (column (reduced N m) (.inl k)) = 0 :=
    periodic_weight ha (periodic_difference hm i j) k
  have h0 : row w (column (fun p => (m p : ℚ)) (.inl k)) = 0 := by
    rw [← mul_zero (N : ℚ),← he]
    simp only [row,column,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    rw [mul_left_comm (N : ℚ),reduced_mul hN]
  have hr : row w (column (fun p => (n p : ℚ)) (.inl k)) =
      row w (column (fun p => ((n-m) p : ℚ)) (.inl k)) := by
    symm
    have ht := sub_zero (row w (column (fun p => (n p : ℚ)) (.inl k)))
    rw [← h0] at ht
    simpa only [column,row,Pi.sub_apply,Int.cast_sub,mul_sub,Finset.sum_sub_distrib] using ht
  rw [hr,mul_assoc]
  exact row_norm _ _ _ fun u => by
    rw [column,Int.norm_cast_rat]
    exact (norm_le_pi_norm (n-m) (u,.inl k)).trans hb

end Block
end SEAC.FiniteRank
