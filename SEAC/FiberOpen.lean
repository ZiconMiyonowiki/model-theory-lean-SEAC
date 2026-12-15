import SEAC.Fibers

/-!
# Keeping all the fiber equations nontrivial on one principal open
-/

noncomputable section
namespace SEAC.Geo
open MvPolynomial

variable {ι : Type} {K : Base ℂ} {x y : ι → ℂ}

def complexPoly (p : FiberPoly K ι) : Polynomial (MvPolynomial ι ℂ) :=
  p.map (MvPolynomial.map (algebraMap K ℂ))

theorem eval_complexPoly (p : FiberPoly K ι) (z : ι → ℂ) :
    (complexPoly p).map (eval z) = atBase p z := by
  unfold complexPoly atBase
  rw [Polynomial.map_map]
  congr 1
  refine RingHom.ext fun q => ?_
  exact (eval_map _ _ _).trans (aeval_def _ _).symm

theorem fiber_open {p : FiberPoly K ι} (h : atBase p x ≠ 0) :
    ∃ Q : Eqn K ι, aeval (Sum.elim x y) Q ≠ 0 ∧
      ∀ z w, aeval (Sum.elim z w) Q ≠ 0 → atBase p z ≠ 0 := by
  have h' : ∃ n, (atBase p x).coeff n ≠ 0 := by
    by_contra! hn
    apply h
    ext n
    exact (hn n).trans (Polynomial.coeff_zero _).symm
  obtain ⟨n,hn⟩ := h'
  have he (z w : ι → ℂ) :
      aeval (Sum.elim z w) (rename Sum.inl (p.coeff n)) = (atBase p z).coeff n := by
    rw [aeval_rename,atBase,Polynomial.coeff_map]
    rfl
  refine ⟨rename Sum.inl (p.coeff n),(he x y).symm ▸ hn,fun z w hz h0 => ?_⟩
  exact hz (by rw [he,h0,Polynomial.coeff_zero])

theorem fiber_family [Fintype ι]
    (hy : ∀ i, IsAlgebraic (Algebra.adjoin K (Set.range x)) (y i)) :
    ∃ (Q : Eqn K ι) (P : Finset (Polynomial (MvPolynomial ι ℂ))),
      aeval (Sum.elim x y) Q ≠ 0 ∧
      ∀ z w, aeval (Sum.elim z w) Q ≠ 0 → ∀ j,
        ∃ p ∈ P, p.map (eval z) ≠ 0 ∧
          ∀ u, models K x y u w → (p.map (eval u)).eval (w j) = 0 := by
  classical
  choose p hp hr using fun j => fiber_equation (hy j)
  choose q hq ha using fun j => fiber_open (y := y) (hp j)
  refine ⟨∏ j, q j, Finset.univ.image (complexPoly ∘ p),?_,fun z w hz j => ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => hq j
  · rw [map_prod,Finset.prod_ne_zero_iff] at hz
    refine ⟨complexPoly (p j),Finset.mem_image_of_mem _ (Finset.mem_univ j),?_,fun u hu => ?_⟩
    · rw [eval_complexPoly]
      exact ha j z w (hz j (Finset.mem_univ j))
    · rw [eval_complexPoly,← eval_fiberEqn]
      apply hu
      rw [eval_fiberEqn]
      exact hr j

end SEAC.Geo
