import SEAC.ParameterEval
import SEAC.RelationSpecialize
import SEAC.ExtendBasis

/-!
# A linear disjointness criterion with algebraically closed constants

We specialize a transcendence basis of C at a point of K and then use
lying over. This avoids assuming that any coefficient is rational in
the basis elements.
-/

noncomputable section
namespace SEAC.Geo
open Set IntermediateField
open scoped Classical

variable {K F C E : Type} [Field K] [Field F] [Field C] [Field E]
  [Algebra K C] [Algebra C E] [Algebra K E] [IsScalarTower K C E]
  [Algebra K F] [Algebra F E] [IsScalarTower K F E] [IsAlgClosed K]
  {α β ι : Type} [Fintype β]

theorem independent_of_base [Infinite K] {t : ι → C} (ht : IsTranscendenceBasis K t)
    (hw : AlgebraicIndependent F (algebraMap C E ∘ t))
    (y : β → F) (hi : LinearIndependent K y) :
    LinearIndependent C (algebraMap F E ∘ y) := by
  let A := Algebra.adjoin K (range t)
  let B := Algebra.adjoin F (range (algebraMap C E ∘ t))
  have : Algebra.IsAlgebraic A C := ht.isAlgebraic
  obtain ⟨φ,hφ,hfg⟩ := scalar_specialization ht.1 hw
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  by_contra hj
  let v (i : β) := (c j)⁻¹ * c i
  have hv : v j = 1 := inv_mul_cancel₀ hj
  obtain ⟨d,hd,hu⟩ := Algebra.IsAlgebraic.exists_integral_multiples A (Finset.univ.image v)
  let u : β → integralClosure A C := fun i => ⟨d • v i,hu _ (Finset.mem_image_of_mem v
    (Finset.mem_univ i))⟩
  obtain ⟨f,g,hf,he⟩ := hfg d hd
  have hue : u j = algebraMap A _ d := by
    apply Subtype.ext
    change d • v j = algebraMap A C d
    rw [hv,Algebra.smul_def,mul_one]
  apply hf
  refine no_relation_specialization A B φ hφ f g he u y hi ?_ hue
  have hsum := congrArg (fun a : E => (algebraMap A C d * (c j)⁻¹) • a) hc
  simp only [smul_zero,Finset.smul_sum,← mul_smul,Function.comp_apply] at hsum
  simpa only [u,Subalgebra.coe_mk,v,Algebra.smul_def,mul_assoc] using hsum

theorem independent_of_equal_trdeg [CharZero K] [Fintype α] (x : α → E)
    (h : Algebra.trdeg K (adjoin K (range x)) = Algebra.trdeg C (adjoin C (range x)))
    (y : β → E) (hy : range y ⊆ (adjoin K (range x) : Set E))
    (hi : LinearIndependent K y) : LinearIndependent C y := by
  let R := adjoin K (range x)
  let z : β → R := fun i => ⟨y i,hy (mem_range_self i)⟩
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis K C
  have hi' : LinearIndependent K z := LinearIndependent.of_comp R.val.toLinearMap hi
  exact independent_of_base hs (extend_independent x h hs.1) z hi'

end SEAC.Geo
