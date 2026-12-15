import SEAC.HeightDegree

/-!
# Integer monomials and row operations
-/

namespace SEAC.Height
open scoped Classical

variable {ι : Type*} [Fintype ι]

noncomputable def word (g : ι → ℂ) (m : ι → ℤ) := ∏ i, g i ^ m i

def torsionRow (g : ι → ℂ) (m : ι → ℤ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ word g m ^ n = 1

variable {g : ι → ℂ} {m q r : ι → ℤ}

theorem word_zero (g : ι → ℂ) : word g 0 = 1 := by simp [word]

theorem word_scale (g : ι → ℂ) (m : ι → ℤ) (k : ℤ) :
    word g (fun i => k*m i) = word g m ^ k := by
  unfold word
  rw [← Finset.prod_zpow]
  apply Finset.prod_congr rfl
  intro i _
  rw [← zpow_mul,mul_comm]

theorem word_add (hn : ∀ i, g i ≠ 0) (m q : ι → ℤ) :
    word g (fun i => m i + q i) = word g m * word g q := by
  unfold word
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun i _ => zpow_add₀ (hn i) _ _)

theorem word_error (hn : ∀ i, g i ≠ 0) {M : ℕ} {k : ℤ}
    (he : ∀ i, (M : ℤ) * q i = k * m i + r i) :
    word g q ^ M = word g m ^ k * word g r := by
  rw [← zpow_natCast,← word_scale,← word_scale,← word_add hn,funext he]

theorem word_clear {B : ℕ} (he : word g q ^ B = 1) :
    word g (fun i => (B : ℤ) * q i) = 1 := by
  rw [word_scale, zpow_natCast, he]

theorem torsionRow_of_one (he : word g m = 1) : torsionRow g m :=
  ⟨1,Nat.one_pos,by rw [he,one_pow]⟩

theorem torsionRow.zpow (h : torsionRow g m) (k : ℤ) :
    ∃ n : ℕ, 0 < n ∧ (word g m ^ k)^n = 1 := by
  obtain ⟨n,hn,he⟩ := h
  refine ⟨n,hn,?_⟩
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, he, one_zpow]

theorem torsionRow.eliminate (h : torsionRow g m) (hn : ∀ i, g i ≠ 0)
    (hq : word g q = 1) (j : ι) :
    torsionRow g (fun i => q j * m i + (-m j) * q i) := by
  unfold torsionRow
  rw [word_add hn (fun i => q j * m i) (fun i => (-m j) * q i),
    word_scale,word_scale,hq,one_zpow,mul_one]
  exact h.zpow _

end SEAC.Height
