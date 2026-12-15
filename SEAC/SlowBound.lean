import SEAC.Slow

/-!
# Removing a self-dependent height bound

A subpolynomial factor f(H) in H ≤ C(R+1) f(H) can be bounded by
a subpolynomial function of R alone, without any monotonicity assumption.
-/

namespace SEAC.Slow
open Filter

variable {f : ℕ → ℕ}

theorem maximum (hf : Slow f) {g : ℕ → ℕ} (b : ℕ)
    (hg : ∀ᶠ n in atTop, g n ≤ n ^ b) :
    Slow fun n => (Finset.range (g n + 1)).sup f := by
  classical
  intro k
  filter_upwards [hg,(hf.pow k).below b] with n hn hb
  obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup (Finset.range (g n + 1))
    (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _)) f
  rw [he]
  exact (hb i ((Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hn)).le

theorem majorant (hf : Slow f) (C : ℕ) :
    ∃ g : ℕ → ℕ, Slow g ∧ ∀ R H : ℕ, H ≤ C * (R+1) * f H → f H ≤ g R := by
  classical
  obtain ⟨M,hM⟩ := eventually_atTop.mp (hf 2)
  let B := fun R => Max.max M ((C * (R+1))^2)
  have hB : ∀ᶠ R in atTop, B R ≤ R^4 := by
    filter_upwards [eventually_ge_atTop M,eventually_ge_atTop (2*C+1)] with R hm hc
    have hr : 1 ≤ R := by omega
    have hu : C * (R+1) ≤ R^2 := by
      calc
        _ ≤ C * (2 * R) := Nat.mul_le_mul_left C (by omega)
        _ = (2 * C) * R := by ring
        _ ≤ R*R := Nat.mul_le_mul_right R (by omega)
        _ = _ := (sq R).symm
    apply max_le
    · exact hm.trans (Nat.le_self_pow (by decide) _)
    · simpa only [← pow_mul] using Nat.pow_le_pow_left hu 2
  refine ⟨_,hf.maximum 4 hB,fun R H hh => ?_⟩
  apply Finset.le_sup (f := f)
  rw [Finset.mem_range,Nat.lt_succ_iff]
  by_cases h : H ≤ M
  · exact h.trans (le_max_left _ _)
  · have hp : 0 < H := by omega
    have he : H * H ≤ (C * (R+1))^2 * H := by
      rw [← sq]
      apply le_trans (Nat.pow_le_pow_left hh 2)
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ (hM H (by omega))
    exact (Nat.le_of_mul_le_mul_right he hp).trans (le_max_right _ _)

end SEAC.Slow
