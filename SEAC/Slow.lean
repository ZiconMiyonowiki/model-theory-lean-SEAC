import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Integer bounds of subpolynomial growth

An elementary convention for the counting arguments. For every
fixed integer power, eventually even that power is bounded by n.
-/

namespace SEAC
open Filter

def Slow (f : ℕ → ℕ) : Prop := ∀ k : ℕ, ∀ᶠ n in atTop, f n ^ k ≤ n

namespace Slow
variable {f g : ℕ → ℕ}

theorem const (c : ℕ) : Slow fun _ => c := fun k => eventually_ge_atTop (c^k)

theorem mono (h : Slow f) (hg : ∀ᶠ n in atTop, g n ≤ f n) : Slow g := by
  intro k
  filter_upwards [hg,h k] with n he hn
  exact le_trans (Nat.pow_le_pow_left he k) hn

theorem max (hf : Slow f) (hg : Slow g) : Slow fun n => Max.max (f n) (g n) := by
  intro k
  filter_upwards [hf k,hg k] with n ha hb
  rcases le_total (f n) (g n) with h|h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem pow (hf : Slow f) (p : ℕ) : Slow fun n => f n ^ p := by
  intro k
  filter_upwards [hf (p*k)] with n hn
  rwa [← pow_mul]

theorem mul (hf : Slow f) (hg : Slow g) : Slow fun n => f n * g n := by
  apply ((hf.max hg).pow 2).mono
  exact Eventually.of_forall fun _ => by
    rw [sq]
    exact Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _)

theorem add (hf : Slow f) (hg : Slow g) : Slow fun n => f n + g n := by
  apply ((const 2).mul (hf.max hg)).mono
  exact Eventually.of_forall fun _ => by
    rw [two_mul]
    exact Nat.add_le_add (le_max_left _ _) (le_max_right _ _)

theorem sup {ι : Type} (s : Finset ι) (u : ι → ℕ → ℕ)
    (hu : ∀ i ∈ s, Slow (u i)) : Slow fun n => s.sup fun i => u i n := by
  classical
  induction s using Finset.induction with
  | empty => simpa using const 0
  | @insert i s h ih =>
    simp only [Finset.sup_insert]
    exact (hu i (Finset.mem_insert_self ..)).max
      (ih fun j hj => hu j (Finset.mem_insert_of_mem hj))

theorem below (hf : Slow f) (b : ℕ) : ∀ᶠ m in atTop, ∀ n ≤ m ^ b, f n < m := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hf (b+1))
  filter_upwards [eventually_gt_atTop ((Finset.range N).sup f),eventually_gt_atTop 1] with m hm hm'
  intro n hn
  by_cases h : n < N
  · exact lt_of_le_of_lt (Finset.le_sup (f := f) (Finset.mem_range.mpr h)) hm
  by_contra! he
  have hpow := Nat.pow_le_pow_left he (b+1)
  have hlt : m^b < m^(b+1) := by
    rw [pow_succ]
    exact lt_mul_of_one_lt_right (pow_pos (by omega) _) hm'
  exact hlt.not_ge (hpow.trans ((hN n (le_of_not_gt h)).trans hn))

end Slow
end SEAC
