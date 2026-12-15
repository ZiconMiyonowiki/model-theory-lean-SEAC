import SEAC.GermBound

/-!
# Algebraic values for a polynomial family

The same parameter polynomial is used throughout. Its parameters take
arbitrary values in K, with no bound on their heights.
-/

noncomputable section
namespace SEAC.Elim
open Filter MvPolynomial

variable {K E : Type} [Field K] [Field E] [Algebra K E] {ι σ : Type}

theorem diag_alg {x : ι → E} {v : E} (hv : IsAlgebraic (Algebra.adjoin K (Set.range x)) v) :
    IsAlgebraic (values K x) (diag v) := by
  let f := diag.comp (algebraMap (Algebra.adjoin K (Set.range x)) E)
  let g : Algebra.adjoin K (Set.range x) →+* values K x :=
    f.codRestrict _ (fun a => values_diag x a.property)
  have hi : Function.Injective g := by
    intro a b h
    exact Subtype.ext (diag.injective (congrArg (fun c : values K x => c.val) h))
  exact hv.ringHom_of_comp_eq g diag hi (RingHom.ext fun _ => rfl)

set_option maxHeartbeats 500000 in
theorem germ_poly {x : ι → E} (z : ℕ → σ → E)
    (hz : ∀ i, IsAlgebraic (values K x) (seq fun n => z n i))
    (p : MvPolynomial σ K) :
    IsAlgebraic (values K x) (seq fun n => aeval (z n) p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [aeval_C]
    exact isAlgebraic_algebraMap (⟨_,values_const x (fun _ => a)⟩ : values K x)
  | add p q hp hq =>
    rw [show seq (fun n => aeval (z n) (p+q)) =
        seq (fun n => aeval (z n) p) + seq (fun n => aeval (z n) q) from
      (seq_eq (g := fun n => aeval (z n) p + aeval (z n) q)).mpr
        (Eventually.of_forall fun n => map_add _ _ _)]
    exact hp.add hq
  | mul_X p i hp =>
    rw [show seq (fun n => aeval (z n) (p*X i)) =
        seq (fun n => aeval (z n) p) * seq (fun n => z n i) from
      (seq_eq (g := fun n => aeval (z n) p * z n i)).mpr
        (Eventually.of_forall fun n => by rw [map_mul,aeval_X])]
    exact hp.mul (hz i)

theorem germ_shift {x y : ι → E} (hy : ∀ i, IsAlgebraic (Algebra.adjoin K (Set.range x)) (y i))
    (v : ℕ → ι → K) (p : MvPolynomial (ι ⊕ ι) K) :
    IsAlgebraic (values K x)
      (seq fun n => aeval (Sum.elim (fun i => x i + algebraMap K E (v n i)) y) p) := by
  refine germ_poly (fun n => Sum.elim (fun i => x i + algebraMap K E (v n i)) y) ?_ p
  rintro (i|i)
  · have h : diag (x i) ∈ values K x :=
      values_diag x (Algebra.subset_adjoin (Set.mem_range_self i))
    have h' := (values K x).add_mem h (values_const x fun n => v n i)
    exact isAlgebraic_algebraMap (⟨_,h'⟩ : values K x)
  · exact diag_alg (hy i)

end SEAC.Elim
