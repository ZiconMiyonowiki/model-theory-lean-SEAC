import SEAC.FiniteRankLists

/-!
# The constant-coefficient conclusion follows from the logarithmic bound

Choose a solution of least rounded height in its period coset. Subtracting
the period from Laurent's estimate preserves the coset and therefore
bounds this minimum uniformly. Thus only Theorem 1.2(ii) is needed as a
Laurent input even for the constant-coefficient branch.
-/

noncomputable section
namespace SEAC.FiniteRank
open MvPolynomial
open scoped Classical

variable {s t : Type} [Fintype s] [Fintype t] {β : s → t → ℂ}

theorem character_add {b : t → ℂ} (hb : ∀ j, b j ≠ 0) (n m : t → ℤ) :
    character b (n+m) = character b n * character b m := by
  simp only [character,Pi.add_apply,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun j _ => zpow_add₀ (hb j) _ _)

omit [Fintype s] in
theorem periods_add (hb : ∀ i j, β i j ≠ 0) {n m : t → ℤ}
    (hn : periods β n) (hm : periods β m) : periods β (n+m) := by
  intro i k
  rw [character_add (hb i),character_add (hb k),hn i k,hm i k]

omit [Fintype s] in
theorem periods_sub_rev {n m : t → ℤ} (h : periods β (n-m)) : periods β (m-n) := by
  intro i k
  rw [← neg_sub]
  have he (b : t → ℂ) : character b (-(n-m)) = (character b (n-m))⁻¹ := by
    simp only [character,Pi.neg_apply,zpow_neg,Finset.prod_inv_distrib]
  rw [he,he,h i k]

variable [Nonempty s]

theorem transfer_constant (hb : ∀ i j, β i j ≠ 0) {c : s → ℂ} {n m : t → ℤ}
    (h : periods β (n-m)) (hm : Nondeg (fun i => c i * character (β i) m)) :
    Nondeg (fun i => c i * character (β i) n) := by
  obtain ⟨k⟩ := (inferInstance : Nonempty s)
  have he : character (β k) (n-m) ≠ 0 := Finset.prod_ne_zero_iff.mpr
    (fun j _ => zpow_ne_zero _ (hb k j))
  convert hm.scale he using 1
  funext i
  rw [mul_assoc,← h i k,← character_add (hb i),show m + (n-m) = n by abel]

omit [Fintype s] [Nonempty s] in
theorem small_in_coset (hb : ∀ i j, β i j ≠ 0) (n : t → ℤ) :
    ∃ m : t → ℤ, periods β (n-m) ∧ ∀ u, periods β u → ‖m‖ < ‖m-u‖ + 1 := by
  have h : ∃ r : ℕ, ∃ m : t → ℤ, periods β (n-m) ∧ ⌈‖m‖⌉₊ ≤ r :=
    ⟨_,n,by simp [periods,character],le_rfl⟩
  obtain ⟨m,hm,hr⟩ := Nat.find_spec h
  refine ⟨m,hm,fun u hu => ?_⟩
  have hp : periods β (n-(m-u)) := by
    rw [show n-(m-u) = n-m+u by abel]
    exact periods_add hb hm hu
  have hl : Nat.find h ≤ ⌈‖m-u‖⌉₊ := Nat.find_min' h ⟨m-u,hp,le_rfl⟩
  exact (Nat.le_ceil ‖m‖).trans_lt ((Nat.cast_le.mpr (hr.trans hl)).trans_lt
    (Nat.ceil_lt_add_one (norm_nonneg (m-u))))

theorem laurentI_of_II (l : LaurentII) : LaurentI := by
  intro s t _ _ _ _ c β hb
  let α := fun i j => Complex.log (β i j)
  have ha (i : s) : base 1 (α i) = β i := by
    funext j
    simp [base,α,Complex.exp_log (hb i j)]
  obtain ⟨B,hB,hl⟩ := scaled_bound l (fun i => C (c i)) α 1
  obtain ⟨A,_,ha'⟩ := absorb (show 0 ≤ B+1 by positivity) (le_refl (0 : ℝ))
  let good := fun n => Nondeg (fun i => c i * character (β i) n)
  refine ⟨(integerBox t ⌈A*2⌉₊).filter good,fun n => ⟨fun hn => ?_,?_⟩⟩
  · obtain ⟨m,hm,hmin⟩ := small_in_coset hb n
    have hg := transfer_constant hb (periods_sub_rev hm) hn
    have hs : solves (fun i => C (c i)) α (reduced 1 m) := by
      simpa only [solves,eval_C,← character_base,ha] using hg
    obtain ⟨u,hu,he⟩ := hl m hs
    simp only [ha] at hu
    have hlog : 0 ≤ Real.log (‖m‖ + 2) := Real.log_nonneg (by linarith [norm_nonneg m])
    have ht := ha' ‖m‖ 0 (norm_nonneg _) (le_refl _) (by linarith [hmin u hu])
    have hM : ‖m‖ ≤ A*2 := by linarith
    refine ⟨m,Finset.mem_filter.mpr ⟨integerBox_mem ?_,hg⟩,hm⟩
    exact fun j => (norm_le_pi_norm m j).trans (hM.trans (Nat.le_ceil _))
  · rintro ⟨m,hm,h⟩
    exact transfer_constant hb h (Finset.mem_filter.mp hm).2

end SEAC.FiniteRank
