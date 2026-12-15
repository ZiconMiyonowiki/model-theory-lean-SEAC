import SEAC.HeightTorsion
import SEAC.HeightApprox
import SEAC.HeightWord
import SEAC.HeightGrid

/-!
# A short relation on a subset of the original support

All constants are chosen before H and the tuple. The input relation
may hold only up to an arbitrary root of unity. The output holds exactly.
-/

noncomputable section
namespace SEAC.Height
open Set Polynomial NumberField _root_.Height
open scoped Classical IntermediateField


def shortFactor (d n : ℕ) : ℝ :=
  (rootExponent (d^n) : ℝ) * (gridFactor n (equationGap (d^n) d))^n

theorem shortFactor_pos (d n : ℕ) : 0 < shortFactor d n := by
  apply mul_pos (by exact_mod_cast rootExponent_pos (d^n) : (0 : ℝ) < rootExponent (d^n))
  exact pow_pos (gridFactor_pos (equationGap_pos _ _) _) _

variable {ι : Type*} [Fintype ι] {d : ℕ} {H : ℝ}

theorem shorten (hH : 1 ≤ H) (g : ι → ℂ) (hn : ∀ i, g i ≠ 0)
    (hg : ∀ i, Equation d H (g i)) (m : ι → ℤ) (hm : m ≠ 0) (ht : torsionRow g m) :
    ∃ q : ι → ℤ, q ≠ 0 ∧ word g q = 1 ∧ (∀ i, m i = 0 → q i = 0) ∧
      ∀ i, |(q i : ℝ)| ≤ shortFactor d (Fintype.card ι) *
        (Real.log H + 1) ^ Fintype.card ι := by
  let n := Fintype.card ι
  let D := d^n
  let B := rootExponent D
  have hB : 0 < B := rootExponent_pos D
  have ht' : 1 ≤ Real.log H + 1 := le_add_of_nonneg_left (Real.log_nonneg hH)
  obtain ⟨L,hL,hgap,hsize⟩ := grid_exists (equationGap_pos D d) ht' n
  obtain ⟨M,k,q,r,hM,hq,hsub,hbound,he,hr⟩ := shrink_row m hm L hL
  have hpow : word g q ^ B = 1 := by
    apply equation_monomial_gap (q := q) hH g r (word g m ^ k) M hn hg (ht.zpow k) hM
    · exact word_error hn he
    · exact grid_error (zero_le_one.trans ht') hM hL hgap r hr
  refine ⟨fun i => (B : ℤ)*q i,?_,word_clear hpow,?_,?_⟩
  · intro h
    apply hq
    funext i
    exact (mul_eq_zero.mp (congrFun h i)).resolve_left (by exact_mod_cast hB.ne')
  · intro i hi
    exact mul_eq_zero_of_right _ (hsub i hi)
  · intro i
    exact scaled_size (B := B) (hbound i) hsize

theorem short_real (d : ℕ) (ι : Type*) [Fintype ι] :
    ∃ C : ℝ, 0 < C ∧ ∀ (H : ℝ), 1 ≤ H → ∀ (g : ι → ℂ),
      (∀ i, g i ≠ 0) → (∀ i, Equation d H (g i)) →
      (∃ m : ι → ℤ, m ≠ 0 ∧ ∃ n : ℕ, 0 < n ∧ (∏ i, g i ^ m i)^n = 1) →
      ∃ q : ι → ℤ, q ≠ 0 ∧ (∏ i, g i ^ q i) = 1 ∧
        ∀ i, |(q i : ℝ)| ≤ C * (Real.log H + 1) ^ Fintype.card ι := by
  refine ⟨_,shortFactor_pos d (Fintype.card ι),?_⟩
  rintro H hH g hn hg ⟨m,hm,ht⟩
  obtain ⟨q,hq,he,_,hs⟩ := shorten hH g hn hg m hm ht
  exact ⟨q,hq,he,hs⟩

def shortConstant (d n : ℕ) := Nat.ceil (shortFactor d n) + n + 1

theorem shortConstant_pos (d n : ℕ) : 0 < shortConstant d n := Nat.succ_pos _

theorem shortFactor_le (d n : ℕ) (hH : 1 ≤ H) :
    shortFactor d n * (Real.log H + 1) ^ n ≤
      (shortConstant d n : ℝ) * (1 + Real.log (H+2)) ^ shortConstant d n := by
  have hK : n ≤ shortConstant d n := by unfold shortConstant; omega
  have hC : shortFactor d n ≤ (shortConstant d n : ℝ) := by
    apply (Nat.le_ceil _).trans
    exact_mod_cast (show Nat.ceil (shortFactor d n) ≤ shortConstant d n by unfold shortConstant; omega)
  have hh : Real.log H + 1 ≤ 1 + Real.log (H+2) := by
    rw [add_comm]
    exact add_le_add_right (Real.log_le_log (by linarith) (by linarith)) _
  have hp : 1 ≤ Real.log H + 1 := le_add_of_nonneg_left (Real.log_nonneg hH)
  exact mul_le_mul hC ((pow_le_pow_left₀ (zero_le_one.trans hp) hh _).trans
    (pow_le_pow_right₀ (hp.trans hh) hK)) (pow_nonneg (zero_le_one.trans hp) _)
    (Nat.cast_nonneg _)

theorem short_relation (d : ℕ) (ι : Type*) [Fintype ι] :
    ∃ K : ℕ, 0 < K ∧ ∀ (H : ℕ), 1 ≤ H → ∀ (g : ι → ℂ),
      (∀ i, g i ≠ 0) → (∀ i, Equation d (H : ℝ) (g i)) →
      (∃ m : ι → ℤ, m ≠ 0 ∧ (∏ i, g i ^ m i) = 1) →
      ∃ q : ι → ℤ, q ≠ 0 ∧ (∏ i, g i ^ q i) = 1 ∧
        ∀ i, |(q i : ℝ)| ≤ (K : ℝ) * (1 + Real.log ((H : ℝ) + 2)) ^ K := by
  refine ⟨_,shortConstant_pos d (Fintype.card ι),?_⟩
  rintro H hH g hn hg ⟨m,hm,he⟩
  have hH' : (1 : ℝ) ≤ H := by exact_mod_cast hH
  obtain ⟨q,hq,he',_,hs⟩ := shorten hH' g hn hg m hm (torsionRow_of_one he)
  exact ⟨q,hq,he',fun i => (hs i).trans (shortFactor_le _ _ hH')⟩

end SEAC.Height
