import SEAC.HeightBox

/-!
# Compressing a nonzero row

Given an integer row m, let M be its largest absolute entry. For a
chosen grid size L, we produce a short nonzero q supported inside m.
The error vector r in M q = k m + r has all entries below M/L.
-/

namespace SEAC.Height
open scoped Classical

variable {ι : Type*} [Fintype ι]

theorem max_coordinate (m : ι → ℤ) (hm : m ≠ 0) :
    ∃ j : ι, 0 < (m j).natAbs ∧ ∀ i, |m i| ≤ ((m j).natAbs : ℤ) := by
  have ne : ∃ i, m i ≠ 0 := by
    by_contra! h
    exact hm (funext h)
  obtain ⟨i,hi⟩ := ne
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun k => (m k).natAbs)
    ⟨i,Finset.mem_univ i⟩
  refine ⟨j,(Int.natAbs_pos.mpr hi).trans_le (hj i (Finset.mem_univ i)),fun k => ?_⟩
  rw [← Int.natCast_natAbs]
  exact_mod_cast hj k (Finset.mem_univ k)

theorem approximate_bound {M N : ℕ} {a k q r : ℤ}
    (hM : 0 < M) (ha : |a| ≤ M) (hk : |k| ≤ N)
    (he : (M : ℤ) * q = k*a + r) (hr : |r| < M) : |q| ≤ N := by
  have hM' : (0 : ℤ) < M := by omega
  have hu : |k*a| ≤ (N : ℤ) * M := by
    rw [abs_mul]
    exact mul_le_mul hk ha (abs_nonneg _) (by omega)
  have hv : (M : ℤ) * |q| < M * ((N : ℤ) + 1) := by
    have hw := abs_add_le (k*a) r
    rw [← he, abs_mul, abs_of_pos hM'] at hw
    linarith
  have ht := (mul_lt_mul_iff_right₀ hM').mp hv
  omega

theorem approximate_nonzero {M : ℕ} {a k q r : ℤ}
    (ha : |a| = M) (hk : k ≠ 0)
    (he : (M : ℤ) * q = k*a + r) (hr : |r| < M) : q ≠ 0 := by
  intro hq
  rw [hq,mul_zero] at he
  have h : r = -(k*a) := by omega
  rw [h,abs_neg,abs_mul,ha] at hr
  exact (not_lt_of_ge (le_mul_of_one_le_left (by omega) (Int.one_le_abs hk))) hr

theorem shrink_row (m : ι → ℤ) (hm : m ≠ 0) (L : ℕ) (hL : 0 < L) :
    ∃ (M : ℕ) (k : ℤ) (q r : ι → ℤ), 0 < M ∧ q ≠ 0 ∧
      (∀ i, m i = 0 → q i = 0) ∧ (∀ i, |q i| ≤ ((L ^ Fintype.card ι : ℕ) : ℤ)) ∧
      (∀ i, (M : ℤ) * q i = k * m i + r i) ∧ (∀ i, L * (r i).natAbs < M) := by
  obtain ⟨j,hj,hmax⟩ := max_coordinate m hm
  let M := (m j).natAbs
  have hM : 0 < M := hj
  obtain ⟨a,b,hab,hbox⟩ := box_collision m M L hL
  let k : ℤ := a.val - (b.val : ℤ)
  let q : ι → ℤ := fun i => piece M L (a.val * m i) - piece M L (b.val * m i)
  let r : ι → ℤ := fun i => (M : ℤ) * q i - k * m i
  have hk : k ≠ 0 := by
    have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
    unfold k
    omega
  have hk' : |k| ≤ ((L ^ Fintype.card ι : ℕ) : ℤ) := by
    unfold k
    exact abs_le.mpr ⟨by omega,by omega⟩
  have he (i) : (M : ℤ) * q i = k * m i + r i := by unfold r; omega
  have hr (i) : L * (r i).natAbs < M := by
    have hs := same_box hM hL (hbox i)
    rw [← sub_mul] at hs
    have ht : (L : ℤ) * |r i| < M := hs
    rw [← Int.natCast_natAbs] at ht
    exact_mod_cast ht
  have hr' (i) : |r i| < (M : ℤ) := by
    have hs := lt_of_le_of_lt (Nat.le_mul_of_pos_left (r i).natAbs hL) (hr i)
    rw [← Int.natCast_natAbs]
    exact_mod_cast hs
  refine ⟨M,k,q,r,hM,?_,?_,fun i => approximate_bound hM (hmax i) hk' (he i) (hr' i),he,hr⟩
  · intro hq
    have hj' : |m j| = (M : ℤ) := (Int.natCast_natAbs _).symm
    exact approximate_nonzero hj' hk (he j) (hr' j) (congrFun hq j)
  · intro i hi
    simp only [q,hi,mul_zero,sub_self]

end SEAC.Height
