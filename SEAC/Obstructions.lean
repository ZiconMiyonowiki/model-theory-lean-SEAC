import SEAC.NoDirection
import SEAC.Level

/-!
# Uniform equations for the two exceptional families

The direction may be chosen after the point. Each nonzero rational
direction costs one bounded-degree polynomial, as does each possible
value in K of a single multiplicative coordinate.
-/

noncomputable section
namespace SEAC.Geo
open MvPolynomial

variable {ι : Type} {K : Base ℂ} {x y : ι → ℂ}

theorem complex_equation (q : MvPolynomial ι K) (hne : aeval x q ≠ 0) :
    ∃ p : MvPolynomial ι ℂ, p ≠ 0 ∧ p.totalDegree = q.totalDegree ∧
      ∀ z : ι → ℂ, eval z p = aeval z q := by
  let p := MvPolynomial.map (algebraMap K ℂ) q
  have he (z : ι → ℂ) : eval z p = aeval z q := (eval_map _ _ _).trans (aeval_def _ _).symm
  refine ⟨p, fun h => hne ((he x).symm.trans (by rw [h,map_zero])), ?_, he⟩
  unfold p totalDegree
  rw [support_map_of_injective _ (algebraMap K ℂ).injective]

variable [Fintype ι]

theorem direction_equations (hK : Flag.FiniteBase K) (hf : Flag.Free K x y)
    (hs : Flag.Strict K x y) (hd : Flag.dim K x y ⊤ = Fintype.card ι)
    (hy : ∀ i, IsAlgebraic (Algebra.adjoin K (Set.range x)) (y i)) :
    ∃ D : ℕ, ∀ v : ι → ℚ, v ≠ 0 →
      ∃ p : MvPolynomial ι ℂ, p ≠ 0 ∧ p.totalDegree ≤ D ∧
        ∀ z w, models K x y z w → models K x y (fun i => z i + (v i : ℂ)) w →
          eval z p = 0 := by
  classical
  obtain ⟨s,hx,hgen⟩ := finite_equations K x y
  choose d hel using eliminate_shift hy
  refine ⟨s.sup d, fun v hv => ?_⟩
  have h := mt (hgen (fun i => x i + (v i : ℂ)) y) (no_direction hK hf hs hd hv)
  push Not at h
  obtain ⟨g,hg,hne⟩ := h
  let u : ι → K := fun i => v i
  have he (z : ι → ℂ) : (fun i => z i + (u i : ℂ)) = fun i => z i + (v i : ℂ) := by
    funext i
    change z i + (algebraMap K ℂ) (v i : K) = _
    rw [map_ratCast]
  obtain ⟨q,hdeg,hq,htr⟩ := hel g u (by rw [he]; exact hne)
  obtain ⟨p,hp,hp',hev⟩ := complex_equation q hq
  refine ⟨p,hp,hp'.le.trans (hdeg.trans (Finset.le_sup hg)),fun z w hm ht => ?_⟩
  rw [hev]
  apply htr z w hm
  rw [he]
  exact ht g (hx g hg)

theorem level_equations (hf : Flag.Free K x y)
    (hy : ∀ i, IsAlgebraic (Algebra.adjoin K (Set.range x)) (y i)) (j : ι) :
    ∃ D : ℕ, ∀ b : ℂ, ∃ p : MvPolynomial ι ℂ, p ≠ 0 ∧ p.totalDegree ≤ D ∧
      ∀ z w, models K x y z w → w j ∈ K → w j = b → eval z p = 0 := by
  obtain ⟨d,he⟩ := eliminate_level j (free_mul_transcendental hf j) (hy j)
  refine ⟨d, fun b => ?_⟩
  by_cases hb : b ∈ K
  · obtain ⟨q,hdeg,hq,htr⟩ := he ⟨b,hb⟩
    obtain ⟨p,hp,hp',hev⟩ := complex_equation q hq
    exact ⟨p,hp,hp'.le.trans hdeg,fun z w hm _ ht => (hev z).trans (htr z w hm ht)⟩
  · exact ⟨1,one_ne_zero,by simp,fun _ _ _ hw ht => (hb (ht ▸ hw)).elim⟩

end SEAC.Geo
