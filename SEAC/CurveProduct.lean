import EAC21.Dimension
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Excluding the full torus product by its exact dimension
-/

noncomputable section
namespace SEAC.Curve
open Set EAC21 MvPolynomial

variable {ι : Type} {B : Set (Aff ι)} {V : Set (Ambient ι)}

theorem relative_product (B : Set (Aff ι)) :
    relativeIdeal B (B ×ˢ torus ι) = ⊥ := by
  apply eq_bot_iff.mpr
  intro P hP
  have h (z : B) : MvPolynomial.map (baseEval z) P = 0 := by
    apply MvPolynomial.funext_set (fun _ => ({0} : Set ℂ)ᶜ)
      (fun _ => (Set.finite_singleton _).infinite_compl)
    intro w hw
    rw [eval_map,map_zero]
    exact mem_relativeIdeal.mp hP z w ⟨z.property,fun i => hw i (mem_univ _)⟩
  change P = 0
  ext d
  rw [show (0 : FibreRing B).coeff d = 0 by simp]
  rw [← baseEval_eq_zero]
  intro z
  rw [← coeff_map,h]
  simp

variable [Fintype ι]

theorem product_dimension (B : Set (Aff ι)) :
    pointDim (B ×ˢ torus ι) = ringKrullDim (BaseRing B) + Fintype.card ι := by
  have he : vanishingIdeal ℂ (coords '' (B ×ˢ torus ι)) = RingHom.ker (restrictPoly B) := by
    ext P
    rw [restrict_ideal (B := B) (V := B ×ˢ torus ι) (Subset.refl _),
      relative_product,RingHom.mem_ker]
    rfl
  let e : PointRing (B ×ˢ torus ι) ≃+* FibreRing B :=
    (Ideal.quotEquivOfEq he).trans (RingHom.quotientKerEquivOfSurjective
      (restrictPoly_surjective B))
  unfold pointDim
  rw [ringKrullDim_eq_of_ringEquiv e,MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    Nat.card_eq_fintype_card]

theorem not_product (hb : ringKrullDim (BaseRing B) = 1)
    (hv : pointDim V = Fintype.card ι) : V ≠ B ×ˢ torus ι := by
  intro h
  rw [h,product_dimension,hb,add_comm,← Nat.cast_succ] at hv
  have he : Fintype.card ι + 1 = Fintype.card ι := by exact_mod_cast hv
  omega

end SEAC.Curve
