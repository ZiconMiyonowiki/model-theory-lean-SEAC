import SEAC.Candidates
import SEAC.FlagImage
import SEAC.ExtendBasis
import SEAC.RankLaws

/-!
# Equations in a single multiplicative coordinate

The polynomial used for a coordinate specializes to a nonzero polynomial
in that coordinate. Its vanishing is an equation on the original tuple.
-/

noncomputable section
namespace SEAC.Geo
open MvPolynomial Cardinal Set

variable {ι : Type} {K : Base ℂ} {x y : ι → ℂ}

theorem dominant_data [Fintype ι] (hd : Flag.dim K x y ⊤ = Fintype.card ι)
    (ha : Flag.adim K x = Fintype.card ι) :
    AlgebraicIndependent K x ∧ ∀ i, IsAlgebraic (Algebra.adjoin K (range x)) (y i) := by
  rw [Flag.dim_top] at hd
  change td K (range x ∪ range y) = _ at hd
  change td K (range x) = _ at ha
  refine ⟨independent_from_card x ((Cardinal.mk_fintype ι).trans ha.symm).le, ?_⟩
  rw [td_union,ha] at hd
  have he : td (extend K (range x)) (range y) = 0 :=
    td_cancel natCast_lt_aleph0 (hd.trans (add_zero _).symm)
  intro i
  exact IntermediateField.isAlgebraic_adjoin_iff.mp
    (td_zero_iff.mp he (y i) (mem_range_self i))

theorem free_mul_transcendental [Fintype ι] (hf : Flag.Free K x y) (j : ι) :
    Transcendental K (y j) := by
  classical
  have h : Pi.single j (1 : ℤ) ≠ (0 : ι → ℤ) := by
    intro he
    simpa using congrFun he j
  simpa only [Flag.rowMul_single] using (hf _ h).2

abbrev FiberPoly (K : Base ℂ) (ι : Type) := Polynomial (MvPolynomial ι K)

def atBase (p : FiberPoly K ι) (z : ι → ℂ) : Polynomial ℂ :=
  p.map (aeval z).toRingHom

theorem fiber_equation {w : ℂ} (h : IsAlgebraic (Algebra.adjoin K (range x)) w) :
    ∃ p : FiberPoly K ι, atBase p x ≠ 0 ∧ (atBase p x).eval w = 0 := by
  let A := Algebra.adjoin K (range x)
  have hn (p : MvPolynomial ι K) : aeval x p ∈ A := by
    unfold A
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨p,rfl⟩
  let f := (aeval (R := K) x).codRestrict A hn
  have hs : Function.Surjective f.toRingHom := by
    intro a
    have ha : a.val ∈ (aeval (R := K) x).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]
      exact a.property
    obtain ⟨p,hp⟩ := ha
    exact ⟨p,Subtype.ext hp⟩
  obtain ⟨q,hq,hr⟩ := h
  obtain ⟨p,rfl⟩ := Polynomial.map_surjective f.toRingHom hs q
  have he : atBase p x = (p.map f.toRingHom).map (algebraMap A ℂ) := by
    rw [Polynomial.map_map]
    rfl
  refine ⟨p, ?_, ?_⟩
  · rw [he]
    exact (Polynomial.map_ne_zero_iff (f := algebraMap A ℂ)
      (fun _ _ h => Subtype.ext h)).mpr hq
  · rw [he, Polynomial.eval_map]
    exact hr

def fiberEqn (j : ι) (p : FiberPoly K ι) : Eqn K ι :=
  p.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr j))

theorem eval_fiberEqn (j : ι) (p : FiberPoly K ι) (z w : ι → ℂ) :
    aeval (Sum.elim z w) (fiberEqn j p) = (atBase p z).eval (w j) := by
  let f := (rename (R := K) (Sum.inl : ι → ι ⊕ ι)).toRingHom
  let g := (aeval (R := K) (Sum.elim z w)).toRingHom
  have he : g.comp f = (aeval z).toRingHom := by
    refine RingHom.ext fun q => ?_
    change aeval (Sum.elim z w) (rename Sum.inl q) = _
    rw [aeval_rename]
    rfl
  have hw : g (X (Sum.inr j)) = w j := aeval_X _ _
  change g (p.eval₂ f (X (Sum.inr j))) = _
  rw [Polynomial.hom_eval₂,he,hw,atBase,Polynomial.eval_map]

end SEAC.Geo
