import SEAC.FiniteRankEquation

/-!
# Jointly separating integral rows

A single rational left inverse suffices both for denominators and for
the size estimates on columns. The rows need not separate by blocks.
-/

noncomputable section
namespace SEAC.FiniteRank
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ]

def Clear (N : ℕ) (x : ℚ) : Prop := ∃ k : ℤ, (N : ℚ) * x = k

theorem Clear.int (x : ℤ) : Clear 1 x := ⟨x,by simp⟩

theorem Clear.den (x : ℚ) : Clear x.den x := by
  refine ⟨x.num,?_⟩
  rw [mul_comm,← eq_div_iff (by exact_mod_cast x.den_nz : (x.den : ℚ) ≠ 0)]
  exact x.num_div_den.symm

theorem Clear.enlarge {N M : ℕ} {x : ℚ} (h : Clear N x) (hd : N ∣ M) : Clear M x := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨m,rfl⟩ := hd
  exact ⟨m * k,by rw [mul_comm N,Nat.cast_mul,mul_assoc,hk,Int.cast_mul,Int.cast_natCast]⟩

theorem Clear.mul {N M : ℕ} {x y : ℚ} (h : Clear N x) (k : Clear M y) :
    Clear (N*M) (x*y) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  exact ⟨a*b,by rw [Nat.cast_mul,mul_mul_mul_comm,ha,hb,Int.cast_mul]⟩

theorem Clear.sum {N : ℕ} {f : κ → ℚ} (h : ∀ k, Clear N (f k)) :
    Clear N (∑ k, f k) := by
  unfold Clear at h
  choose m hm using h
  exact ⟨∑ k, m k,by rw [Finset.mul_sum,Int.cast_sum]; exact Finset.sum_congr rfl (fun k _ => hm k)⟩

theorem Clear.int_mul (n : ℤ) {N : ℕ} {x : ℚ} (h : Clear N x) : Clear N (n*x) := by
  simpa only [one_mul] using (Clear.int n).mul h

def row (m : ι → ℤ) (v : ι → ℚ) : ℚ := ∑ i, (m i : ℚ) * v i

theorem row_clear (m : ι → ℤ) {N : ℕ} {v : ι → ℚ} (h : ∀ i, Clear N (v i)) :
    Clear N (row m v) := Clear.sum (fun i => Clear.int_mul _ (h i))

def Separates (w : κ → ι → ℤ) : Prop :=
  ∀ v : ι → ℚ, (∀ k, row (w k) v = 0) → v = 0

def rowMap (w : κ → ι → ℤ) : (ι → ℚ) →ₗ[ℚ] (κ → ℚ) where
  toFun v k := row (w k) v
  map_add' u v := by ext k; simp [row,mul_add,Finset.sum_add_distrib]
  map_smul' c v := by ext k; simp [row,Finset.mul_sum,mul_left_comm]

theorem recover {w : κ → ι → ℤ} (h : Separates w) :
    ∃ L : ι → κ → ℚ, ∀ (v : ι → ℚ) (i : ι), v i = ∑ k, L i k * row (w k) v := by
  have hin : LinearMap.ker (rowMap w) = ⊥ := by
    refine eq_bot_iff.mpr (fun v hv => h v (fun k => ?_))
    exact congrFun (LinearMap.mem_ker.mp hv) k
  obtain ⟨f,hf⟩ := (rowMap w).exists_leftInverse_of_injective hin
  refine ⟨fun i k => f (Pi.single k 1) i, fun v i => ?_⟩
  have ht : ∑ k, row (w k) v • Pi.single k (1 : ℚ) = rowMap w v := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply,rowMap]
  have he := congrArg (fun a => f a i) ht
  simp only [map_sum,Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul] at he
  rw [show f (rowMap w v) = v from DFunLike.congr_fun hf v] at he
  simpa only [mul_comm] using he.symm

theorem recover_den {w : κ → ι → ℤ} (h : Separates w) (M : ℕ) (hM : 0 < M) :
    ∃ N : ℕ, 0 < N ∧ ∀ v : ι → ℚ, (∀ k, Clear M (row (w k) v)) → ∀ i, Clear N (v i) := by
  obtain ⟨L,hL⟩ := recover h
  let D := ∏ p : ι × κ, (L p.1 p.2).den
  have hD : 0 < D := Finset.prod_pos fun p _ => Rat.den_pos _
  refine ⟨D*M,mul_pos hD hM,fun v hv i => ?_⟩
  rw [hL v i]
  apply Clear.sum
  intro k
  apply Clear.mul _ (hv k)
  exact (Clear.den _).enlarge (Finset.dvd_prod_of_mem (fun p : ι × κ => (L p.1 p.2).den)
    (Finset.mem_univ (i,k)))

/-- Recover a coordinate even if each row uses its own error bound. -/
theorem recover_norm {w : κ → ι → ℤ} (h : Separates w) (B : κ → ℝ) (hB : ∀ k, 0 ≤ B k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : ι → ℚ) (r : ℝ), 0 ≤ r →
      (∀ k, ‖row (w k) v‖ ≤ B k * r) → ∀ i, ‖v i‖ ≤ C * r := by
  obtain ⟨L,hL⟩ := recover h
  let E := fun i => ∑ k, ‖L i k‖ * B k
  have hE (i : ι) : 0 ≤ E i := Finset.sum_nonneg fun k _ => mul_nonneg (norm_nonneg _) (hB k)
  refine ⟨∑ i, E i,Finset.sum_nonneg fun i _ => hE i,fun v r hr hv i => ?_⟩
  calc
    ‖v i‖ = ‖∑ k, L i k * row (w k) v‖ := by rw [hL v i]
    _ ≤ ∑ k, ‖L i k * row (w k) v‖ := norm_sum_le _ _
    _ ≤ E i * r := by
      unfold E
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [norm_mul,mul_assoc]
      exact mul_le_mul_of_nonneg_left (hv k) (norm_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun j _ => hE j) (Finset.mem_univ i)) hr

theorem row_norm (m : ι → ℤ) (v : ι → ℚ) (r : ℝ) (h : ∀ i, ‖v i‖ ≤ r) :
    ‖row m v‖ ≤ (∑ i, ‖(m i : ℚ)‖) * r := by
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (h i) (norm_nonneg _)

end SEAC.FiniteRank
