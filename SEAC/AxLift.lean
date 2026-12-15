import SEAC.AxDegree
import SEAC.FlagKernel
import EAC21.ArcCharacter

/-!
# Specializing row values along a generic point in an extension field
-/

noncomputable section
namespace SEAC.Ax
open Set Cardinal Module Submodule
open EAC21.Arc
open scoped Classical
open IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin

variable {K E F H ι κ : Type} [Field K] [Field E] [Field F] [Field H]
    [Algebra K E] [Algebra K F] [Algebra K H]

def evalToAdjoin (K : Type) [Field K] [Algebra K E] (x : ι → E) :
    MvPolynomial ι K →ₐ[K] Algebra.adjoin K (range x) :=
  (MvPolynomial.aeval (R := K) x).codRestrict (Algebra.adjoin K (range x))
    (fun p => by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨_,rfl⟩)

theorem evalToAdjoin_surjective (K : Type) [Field K] [Algebra K E] (x : ι → E) :
    Function.Surjective (evalToAdjoin K x) := by
  rintro ⟨b,hb⟩
  rw [Algebra.adjoin_range_eq_range_aeval] at hb
  obtain ⟨p,rfl⟩ := hb
  exact ⟨p,rfl⟩

theorem evalToAdjoin_ker (K : Type) [Field K] [Algebra K E] (x : ι → E) :
    RingHom.ker (evalToAdjoin K x) = RingHom.ker (MvPolynomial.aeval (R := K) x) := by
  ext p
  rw [RingHom.mem_ker,RingHom.mem_ker,← Subtype.val_inj]
  rfl

theorem lift_generic {x : ι → E} {y : ι → F}
    (h : RingHom.ker (MvPolynomial.aeval (R := K) x) =
      RingHom.ker (MvPolynomial.aeval (R := K) y)) :
    ∃ f : adjoin K (range x) →ₐ[K] F,
      ∀ i, f ⟨x i,subset_adjoin _ _ (mem_range_self i)⟩ = y i := by
  obtain ⟨g,hg⟩ := Flag.ker_equiv (evalToAdjoin K x) (evalToAdjoin K y)
    (evalToAdjoin_surjective _ _) (evalToAdjoin_surjective _ _)
    (by rw [evalToAdjoin_ker,evalToAdjoin_ker,h])
  let U := adjoin K (range x)
  let V := adjoin K (range y)
  let R := Algebra.adjoin K (range x)
  let S := Algebra.adjoin K (range y)
  let e : U ≃ₐ[K] V := IsFractionRing.algEquivOfAlgEquiv g
  refine ⟨V.val.comp e.toAlgHom,fun i => ?_⟩
  let p : MvPolynomial ι K := MvPolynomial.X i
  have e' (u : R) : e (algebraMap R U u) = algebraMap S V (g u) :=
    IsFractionRing.algEquivOfAlgEquiv_algebraMap g _
  have he : (⟨x i,subset_adjoin _ _ (mem_range_self i)⟩ : U) =
      algebraMap R U (evalToAdjoin K x p) :=
    Subtype.ext (MvPolynomial.aeval_X x i).symm
  rw [he,AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,e',hg]
  exact MvPolynomial.aeval_X y i

theorem deg_pair_map (f : F →ₐ[K] E) (x y : ι → F) :
    deg K (range (f ∘ x) ∪ range (f ∘ y)) = deg K (range x ∪ range y) := by
  rw [range_comp,range_comp,← image_union,deg_map]

variable [Fintype ι]

theorem dot_map (f : F →ₐ[K] E) (x : ι → F) (m : ι → ℤ) :
    dot (f ∘ x) m = f (dot x m) := by
  simp [dot]

theorem char_map (f : F →ₐ[K] E) (y : ι → F) (m : ι → ℤ) :
    charEval (f ∘ y) m = f (charEval y m) := by
  simp [charEval,map_zpow₀]

theorem deg_projection_map (f : F →ₐ[K] E) (x y : ι → F) (m : κ → ι → ℤ) :
    deg K (range (dot (f ∘ x) ∘ m) ∪ range (charEval (f ∘ y) ∘ m)) =
    deg K (range (dot x ∘ m) ∪ range (charEval y ∘ m)) := by
  have h₁ : dot (f ∘ x) ∘ m = f ∘ (dot x ∘ m) := funext fun i => dot_map f x (m i)
  have h₂ : charEval (f ∘ y) ∘ m = f ∘ (charEval y ∘ m) := funext fun i => char_map f y (m i)
  rw [h₁,h₂,deg_pair_map]

end SEAC.Ax
