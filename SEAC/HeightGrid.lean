import SEAC.HeightAbsolute

/-!
# Choosing a grid uniformly in the height parameter
-/

noncomputable section
namespace SEAC.Height
open Set Polynomial NumberField _root_.Height
open scoped Classical IntermediateField


def gridFactor (n : ℕ) (ε : ℝ) := n / ε + 2

theorem gridFactor_pos {ε : ℝ} (hε : 0 < ε) (n : ℕ) : 0 < gridFactor n ε := by
  unfold gridFactor
  positivity

theorem grid_exists {ε t : ℝ} (hε : 0 < ε) (ht : 1 ≤ t) (n : ℕ) :
    ∃ L : ℕ, 0 < L ∧ (n : ℝ)*t < ε * L ∧ (L : ℝ) ≤ gridFactor n ε * t := by
  have ht' : 0 < t := zero_lt_one.trans_le ht
  let a : ℝ := n * t / ε
  refine ⟨Nat.ceil a + 1,Nat.succ_pos _,?_,?_⟩
  · rw [mul_comm ε]
    apply (div_lt_iff₀ hε).mp
    exact lt_of_le_of_lt (Nat.le_ceil a) (by norm_num)
  · have hl := Nat.ceil_lt_add_one (show 0 ≤ a by unfold a; positivity)
    have he : (n : ℝ) / ε * t = a := by rw [div_mul_eq_mul_div]
    rw [Nat.cast_add,Nat.cast_one,gridFactor,add_mul,he]
    linarith

theorem grid_error {ι : Type*} [Fintype ι] {ε t : ℝ} (ht : 0 ≤ t)
    {M L : ℕ} (hM : 0 < M) (hL : 0 < L) (hb : (Fintype.card ι : ℝ) * t < ε * L)
    (r : ι → ℤ) (hr : ∀ i, L * (r i).natAbs < M) :
    t * ((∑ i, (r i).natAbs : ℕ) : ℝ) < ε * M := by
  have hsum : L * (∑ i, (r i).natAbs) ≤ Fintype.card ι * M := by
    rw [Finset.mul_sum]
    simpa using Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => (hr i).le)
  have hs : (L : ℝ) * ((∑ i, (r i).natAbs : ℕ) : ℝ) ≤ (Fintype.card ι : ℝ) * M := by
    exact_mod_cast hsum
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  apply (mul_lt_mul_iff_right₀ hL').mp
  linarith [mul_le_mul_of_nonneg_left hs ht, mul_lt_mul_of_pos_right hb hM']

theorem scaled_size {B L n : ℕ} {q : ℤ} {C t : ℝ}
    (hq : |q| ≤ ((L^n : ℕ) : ℤ)) (hl : (L : ℝ) ≤ C * t) :
    |(((B : ℤ) * q : ℤ) : ℝ)| ≤ B * C^n * t^n := by
  rw [Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
    mul_assoc, ← mul_pow]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact (show |(q : ℝ)| ≤ (L : ℝ)^n by exact_mod_cast hq).trans
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hl _)

end SEAC.Height
