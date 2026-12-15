import SEAC.Elimination

/-!
# Restricting the value of one multiplicative coordinate

For a transcendental coordinate, each constant value over K imposes
a nontrivial equation on the additive coordinates with a uniform
degree bound independent of the value.
-/

noncomputable section
namespace SEAC.Geo
open MvPolynomial

variable {ι : Type} {K : Base ℂ} {x y : ι → ℂ}

theorem eliminate_level (j : ι) (ht : Transcendental K (y j))
    (hy : IsAlgebraic (Algebra.adjoin K (Set.range x)) (y j)) :
    ∃ d : ℕ, ∀ b : K, ∃ q : MvPolynomial ι K, q.totalDegree ≤ d ∧ aeval x q ≠ 0 ∧
        ∀ z w, models K x y z w → w j = b → aeval z q = 0 := by
  by_contra! hn
  choose b hq using hn
  let e := aeval (R := K) (Sum.elim x y)
  let s := fun n => y j - (b n : ℂ)
  let p : ℕ → Eqn K ι := fun n => X (Sum.inr j) - C (b n)
  have he (n : ℕ) (z w : ι → ℂ) :
      aeval (Sum.elim z w) (p n) = w j - (b n : ℂ) := by simp [p]
  have hx (i : ι) : x i ∈ e.range := ⟨X (Sum.inl i),by simp [e]⟩
  have hs (n : ℕ) : s n ∈ e.range := ⟨p n,he n x y⟩
  have hne (n : ℕ) : s n ≠ 0 := sub_ne_zero.mpr fun h =>
    ht (h.symm ▸ isAlgebraic_algebraMap (R := K) (A := ℂ) (b n))
  have ha : IsAlgebraic (Elim.values K x) (Elim.seq s) := by
    exact (Elim.diag_alg hy).sub (isAlgebraic_algebraMap
      (⟨_,Elim.values_const x b⟩ : Elim.values K x))
  obtain ⟨n,q,hd,hxq,t,⟨r,hr⟩,h⟩ := Elim.extract (s := s) (x := x) e.range hx hs hne ha
  change aeval (Sum.elim x y) r = t at hr
  rw [← hr] at h
  have hm' : aeval (Sum.elim x y) (p n) * aeval (Sum.elim x y) r = aeval x q := by
    rw [he]
    exact h
  obtain ⟨z,w,hm,hz,hzq⟩ := hq n q hd hxq
  exact hzq (shifted_transfer (p n) r q hm' hm ((he n z w).trans (sub_eq_zero.mpr hz)))

end SEAC.Geo
