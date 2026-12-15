import SEAC.GermExtract
import SEAC.Candidates
import Mathlib.Algebra.MvPolynomial.Monad

/-!
# Eliminating the multiplicative coordinates with uniform degree

For a fixed equation, the shift of the additive variables can be
arbitrary in K. If the shifted equation does not hold at the reference
point, it cuts out a locus whose additive projection satisfies a
nontrivial equation of uniformly bounded degree.
-/

noncomputable section
namespace SEAC.Geo
open MvPolynomial EAC21

variable {ι : Type} {K : Base ℂ} {x y : ι → ℂ}

def shift (v : ι → K) (p : Eqn K ι) : Eqn K ι :=
  bind₁ (Sum.elim (fun i => X (Sum.inl i) + C (v i)) (fun i => X (Sum.inr i))) p

theorem eval_shift (v : ι → K) (p : Eqn K ι) (z w : Aff ι) :
    aeval (Sum.elim z w) (shift v p) =
      aeval (Sum.elim (fun i => z i + (v i : ℂ)) w) p := by
  rw [shift,aeval_bind₁]
  congr 2
  funext i
  cases i <;> simp

theorem shifted_extract
    (hy : ∀ i, IsAlgebraic (Algebra.adjoin K (Set.range x)) (y i))
    (p : Eqn K ι) (v : ℕ → ι → K)
    (hv : ∀ n, aeval (Sum.elim (fun i => x i + (v n i : ℂ)) y) p ≠ 0) :
    ∃ (n : ℕ) (q : MvPolynomial ι K), q.totalDegree ≤ n ∧
      aeval x q ≠ 0 ∧ ∃ t ∈ (aeval (R := K) (Sum.elim x y)).range,
       aeval (Sum.elim x y) (shift (v n) p) * t = aeval x q := by
  let e := aeval (R := K) (Sum.elim x y)
  let s := fun n => e (shift (v n) p)
  have hx (i : ι) : x i ∈ e.range := ⟨X (Sum.inl i),by simp [e]⟩
  have hs (n : ℕ) : s n ∈ e.range := ⟨shift (v n) p,rfl⟩
  have he : s = fun n => aeval (Sum.elim (fun i => x i + (v n i : ℂ)) y) p :=
    funext fun n => eval_shift (v n) p x y
  have hne (n : ℕ) : s n ≠ 0 := by rw [he]; exact hv n
  have ha : IsAlgebraic (Elim.values K x) (Elim.seq s) := by
    rw [he]
    exact Elim.germ_shift (x := x) (y := y) (K := K) (E := ℂ) hy v p
  exact Elim.extract (s := s) (x := x) e.range hx hs hne ha

theorem shifted_transfer (p r : Eqn K ι) (q : MvPolynomial ι K)
    (h : aeval (Sum.elim x y) p * aeval (Sum.elim x y) r = aeval x q)
    {z w : ι → ℂ} (hm : models K x y z w) (hz : aeval (Sum.elim z w) p = 0) :
    aeval z q = 0 := by
  have ht : aeval (Sum.elim x y) (p * r - rename Sum.inl q) = 0 := by
    rw [map_sub,map_mul,sub_eq_zero,aeval_rename]
    exact h
  have heq := hm _ ht
  rw [map_sub,map_mul,hz,zero_mul,aeval_rename,zero_sub,neg_eq_zero] at heq
  exact heq

theorem eliminate_shift
    (hy : ∀ i, IsAlgebraic (Algebra.adjoin K (Set.range x)) (y i))
    (p : Eqn K ι) :
    ∃ d : ℕ, ∀ v : ι → K, aeval (Sum.elim (fun i => x i + (v i : ℂ)) y) p ≠ 0 →
      ∃ q : MvPolynomial ι K, q.totalDegree ≤ d ∧ aeval x q ≠ 0 ∧
        ∀ z w, models K x y z w →
          aeval (Sum.elim (fun i => z i + (v i : ℂ)) w) p = 0 → aeval z q = 0 := by
  by_contra! hn
  choose v hv hq using hn
  obtain ⟨n,q,hd,hxq,t,⟨r,hr⟩,h⟩ := shifted_extract hy p v hv
  change aeval (Sum.elim x y) r = t at hr
  rw [← hr] at h
  obtain ⟨z,w,hm,hz,hzq⟩ := hq n q hd hxq
  exact hzq (shifted_transfer (shift (v n) p) r q h hm ((eval_shift _ _ _ _).trans hz))

end SEAC.Geo
