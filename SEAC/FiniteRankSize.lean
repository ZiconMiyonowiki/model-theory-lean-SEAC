import SEAC.FiniteRankJoint
import SEAC.FiniteRankLog

/-!
# Bounding the period column using the size of the actual point
-/

noncomputable section
namespace SEAC.FiniteRank

theorem period_norm : 1 ≤ ‖Rel.tau‖ := by
  rw [Rel.tau,norm_mul,norm_mul,Complex.norm_real,Complex.norm_I,
    Real.norm_of_nonneg Real.pi_pos.le]
  rw [show ‖(2 : ℂ)‖ = 2 by norm_num]
  linarith [Real.two_le_pi]

variable {ι η J : Type} [Fintype ι] [Fintype η]

omit [Fintype ι] in
theorem scaled_point (a : η → ℂ) {N : ℕ} (hN : 0 < N) (n : Index ι η → ℤ) (i : ι) :
    (N : ℂ) * point a (reduced N n) i =
      ∑ j, (n (i,.inl j) : ℂ) * a j + (n (i,.inr ()) : ℂ) * Rel.tau := by
  have he (p : Index ι η) : (N : ℂ) * (reduced N n p : ℂ) = (n p : ℂ) := by
    exact_mod_cast reduced_mul hN n p
  rw [point,split_phase,Pos.dot,mul_add,Finset.mul_sum]
  simp only [Function.comp_apply,Rat.smul_def,← mul_assoc,he]

theorem period_entry {n : Index ι η → ℤ} {N : ℕ} (hN : 0 < N) {a : η → ℂ}
    {R T : ℝ} (hR : ‖point a (reduced N n)‖ ≤ R)
    (ht : ∀ i j, ‖n (i,.inl j)‖ ≤ T) (i : ι) :
    ‖n (i,.inr ())‖ ≤ (N : ℝ) * R + (∑ j, ‖a j‖) * T := by
  let x := point a (reduced N n)
  let u := ∑ j, (n (i,.inl j) : ℂ) * a j
  have hu : ‖u‖ ≤ (∑ j, ‖a j‖) * T := by
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul,Complex.norm_intCast,mul_comm,← Int.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (ht i j) (norm_nonneg _)
  have he : (n (i,.inr ()) : ℂ) * Rel.tau = (N : ℂ) * x i - u := by
    rw [show (N : ℂ) * x i = _ from scaled_point a hN n i,add_sub_cancel_left]
  calc
    _ ≤ ‖n (i,.inr ())‖ * ‖Rel.tau‖ := le_mul_of_one_le_right (norm_nonneg _) period_norm
    _ = ‖(n (i,.inr ()) : ℂ) * Rel.tau‖ := by
      rw [norm_mul,Complex.norm_intCast,Int.norm_eq_abs]
    _ = ‖(N : ℂ) * x i - u‖ := by rw [he]
    _ ≤ ‖(N : ℂ) * x i‖ + ‖u‖ := norm_sub_le _ _
    _ ≤ _ := by
      rw [norm_mul,Complex.norm_natCast]
      exact add_le_add (mul_le_mul_of_nonneg_left ((norm_le_pi_norm x i).trans hR)
        (Nat.cast_nonneg _)) hu

theorem matrix_height {n : Index ι η → ℤ} {N : ℕ} (hN : 0 < N) {a : η → ℂ}
    {R T : ℝ} (hr : 0 ≤ R) (ht : 0 ≤ T) (hR : ‖point a (reduced N n)‖ ≤ R)
    (hb : ∀ i j, ‖n (i,.inl j)‖ ≤ T) :
    ‖n‖ ≤ (N : ℝ) * R + (1 + ∑ j, ‖a j‖) * T := by
  have h : 0 ≤ (∑ j, ‖a j‖) * T := mul_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) ht
  have h' := mul_nonneg (Nat.cast_nonneg (α := ℝ) N) hr
  apply (pi_norm_le_iff_of_nonneg (by linarith)).mpr
  rintro ⟨i,j|u⟩
  · exact (hb i j).trans (by linarith)
  · exact (period_entry hN hR hb i).trans (by linarith)

variable [Nonempty ι] [Fintype J] {A : Submodule ℚ ℂ} {a : η → ℂ} {b : J → Block ι}

theorem coordinate_bound (g : Gunaydin) (l : LaurentII) (ha : Pos.Parameters A a)
    (hb : Separates (differences b)) :
    ∃ N B : ℕ, 0 < N ∧ ∀ (R : ℕ) (z : ι → ℂ), (∀ j, (b j).valid z) →
      (∀ i, z i ∈ A) → ‖z‖ ≤ R → ∃ n : Index ι η → ℤ,
        z = point a (reduced N n) ∧ ∀ i j, ‖n (i,.inl j)‖ ≤ (↑(B * (1 + logSize R)) : ℝ) := by
  obtain ⟨N,hN,h⟩ := joint_den g ha hb
  obtain ⟨C,hC,h'⟩ := joint_bound l ha hb hN
  let e := 1 + ∑ j, ‖a j‖
  have he : 1 ≤ e := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  obtain ⟨B,hB⟩ := logarithm_bound (mul_nonneg (zero_le_one.trans he) hC)
    (Nat.cast_nonneg (α := ℝ) N)
  refine ⟨N,B,hN,fun R z hz hzA hR => ?_⟩
  obtain ⟨q,rfl⟩ := exists_coords ha z hzA
  obtain ⟨n,rfl⟩ := h q hz
  have hn := h' n hz
  have hl : 0 ≤ Real.log (‖n‖ + 2) := Real.log_nonneg (by linarith [norm_nonneg n])
  have ht : 0 ≤ C * (1 + Real.log (‖n‖ + 2)) := by positivity
  have hM := matrix_height hN (Nat.cast_nonneg _) ht hR hn
  refine ⟨n,rfl,fun i j => (hn i j).trans ?_⟩
  apply (le_mul_of_one_le_left ht he).trans
  rw [← mul_assoc]
  exact hB _ _ (norm_nonneg n) (by rw [mul_assoc e C]; exact hM)

end SEAC.FiniteRank
