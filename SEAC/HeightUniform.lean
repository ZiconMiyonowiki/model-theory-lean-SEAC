import SEAC.HeightFinite
import Mathlib.Order.Interval.Set.Nat

/-!
# A uniform gap for number field heights

Only the degree bound occurs in the constants. A single exponent
annihilates every sufficiently small nonzero element.
-/

noncomputable section
namespace SEAC.Height
open Set Polynomial NumberField _root_.Height
open scoped Classical IntermediateField


def cutoff (D : ℕ) := (rootPool D 2).ncard

def rootExponent (D : ℕ) := (cutoff D).factorial

def fieldGap (D : ℕ) : ℝ := Real.log 2 / ((cutoff D : ℝ) + 1)

theorem rootExponent_pos (D : ℕ) : 0 < rootExponent D := Nat.factorial_pos _

theorem fieldGap_pos (D : ℕ) : 0 < fieldGap D :=
  div_pos (Real.log_pos one_lt_two) (by positivity)

variable {K : Type*} [Field K]

theorem collision {x : K} (hx : x ≠ 0) {B a b : ℕ}
    (ha : a ≤ B) (hb : b ≤ B) (hab : a ≠ b) (he : x ^ a = x ^ b) :
    x ^ B.factorial = 1 := by
  have step (i j : ℕ) (hi : i ≤ B) (hj : j < i) (hij : x ^ i = x ^ j) :
      x ^ B.factorial = 1 := by
    have hp : x ^ (i-j) = 1 := by
      apply mul_right_cancel₀ (pow_ne_zero j hx)
      rw [← pow_add, Nat.sub_add_cancel hj.le, hij, one_mul]
    obtain ⟨r,hr⟩ := Nat.dvd_factorial (Nat.sub_pos_of_lt hj) ((Nat.sub_le _ _).trans hi)
    rw [hr, pow_mul, hp, one_pow]
  rcases hab.lt_or_gt with h|h
  · exact step b a hb h he.symm
  · exact step a b ha h he

variable [NumberField K]

theorem power_small {D : ℕ} {x : K} (h : logHeight₁ x < fieldGap D) {n : ℕ}
    (hn : n ≤ cutoff D) : logHeight₁ (x ^ n) < Real.log 2 := by
  have hp : (0 : ℝ) < (cutoff D : ℝ) + 1 := by positivity
  have ht := (lt_div_iff₀ hp).mp h
  rw [logHeight₁_pow, mul_comm]
  have hn' : (n : ℝ) ≤ (cutoff D : ℝ) := by exact_mod_cast hn
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (hn'.trans (le_add_of_nonneg_right zero_le_one)) (zero_le_logHeight₁ _)) ht

theorem field_small {D : ℕ} (hd : Module.finrank ℚ K ≤ D) {x : K} (hx : x ≠ 0)
    (h : logHeight₁ x < fieldGap D) : x ^ rootExponent D = 1 := by
  let σ : K →+* ℂ := Classical.choice inferInstance
  have hsize : (rootPool D 2).ncard < (Set.Iic (cutoff D)).ncard := by
    rw [Set.ncard_Iic_nat]
    exact Nat.lt_succ_self _
  obtain ⟨a,ha,b,hb,hab,he⟩ := Set.exists_ne_map_eq_of_ncard_lt_of_maps_to
    (f := fun n => σ (x ^ n)) hsize
      (fun _ hn => small_mem_rootPool hd (power_small h hn) σ) (finite_rootPool D 2)
  exact collision hx ha hb hab (σ.injective he)

theorem field_gap {D : ℕ} (hd : Module.finrank ℚ K ≤ D) {x : K} (hx : x ≠ 0)
    (h : x ^ rootExponent D ≠ 1) : fieldGap D ≤ logHeight₁ x :=
  le_of_not_gt (fun hl => h (field_small hd hx hl))

end SEAC.Height
