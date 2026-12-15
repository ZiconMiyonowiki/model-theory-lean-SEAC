import EAC21.Parametrization
import EAC21.Zariski
import EAC21.Dimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A separating projection retaining every additive coordinate
-/
noncomputable section
namespace SEAC.Dom
open Filter Topology Set EAC21 MvPolynomial
open scoped Classical BigOperators
variable {ι σ : Type} [Fintype ι] [Fintype σ]

open EAC21.Separating

theorem extend_free {p : Ideal (MvPolynomial σ ℂ)} {t : Set σ}
    (ht : AlgebraicIndepOn ℂ (coordinate p) t) :
    ∃ F : Family p, t ⊆ F.free := by
  let S := {s : Set σ | t ⊆ s ∧ AlgebraicIndepOn ℂ (coordinate p) s}
  obtain ⟨s,hs,hmax⟩ := Set.Finite.exists_maximalFor id S (Set.toFinite _) ⟨t,subset_rfl,ht⟩
  have h (i : ↥(sᶜ : Set σ)) : ¬ AlgebraicIndepOn ℂ (coordinate p) (insert i.val s) := by
    intro h'
    have hsub : insert i.val s ⊆ s :=
      hmax ⟨hs.1.trans (Set.subset_insert _ _),h'⟩ (Set.subset_insert _ _)
    exact i.property (hsub (Set.mem_insert _ _))
  choose Q hQ hvar hreg using fun i => choose_relation (p := p) hs.2 (h i)
  exact ⟨⟨s,hs.2,Q,hQ,hvar,hreg⟩,hs.1⟩

abbrev idealOf (V : Set (Ambient ι)) : Ideal (AmbientPoly ι) :=
  vanishingIdeal ℂ (coords '' V)

omit [Fintype ι] in
theorem additive_independent {V : Set (Ambient ι)} (h : Dominates univ V) :
    AlgebraicIndependent ℂ (fun i : ι => coordinate (idealOf V) (Sum.inr i)) := by
  rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero]
  intro P hp
  change aeval (coordinate (idealOf V) ∘ Sum.inr) P = 0 at hp
  rw [← aeval_rename, aeval_coordinate, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.eq_zero_iff_mem] at hp
  have hP : P ∈ vanishingIdeal ℂ (Prod.fst '' V) := by
    rintro _ ⟨w,hw,rfl⟩
    have he := mem_vanishingIdeal_iff.mp hp _ (mem_image_of_mem _ hw)
    rw [aeval_rename] at he
    exact he
  apply MvPolynomial.funext
  intro x
  rw [map_zero, ← aeval_eq_eval]
  exact h (mem_univ x) _ hP


theorem choose_projection {V : Set (Ambient ι)} (h : Dominates univ V) :
    ∃ F : Family (idealOf V), ∀ i, Sum.inr i ∈ F.free := by
  let e := Equiv.ofInjective (Sum.inr : ι → ι ⊕ ι) Sum.inr_injective
  have he : AlgebraicIndepOn ℂ (coordinate (idealOf V)) (range (Sum.inr : ι → ι ⊕ ι)) := by
    unfold AlgebraicIndepOn
    have hk := (additive_independent h).comp e.symm e.symm.injective
    have hf : (fun i : ι => coordinate (idealOf V) (Sum.inr i)) ∘ e.symm =
        (fun i : range (Sum.inr : ι → ι ⊕ ι) => coordinate (idealOf V) i) := by
      funext i
      have hco : Sum.inr (e.symm i) = i.val := congrArg Subtype.val (e.apply_symm_apply i)
      simp only [Function.comp_apply,hco]
    rwa [hf] at hk
  obtain ⟨F,hF⟩ := extend_free he
  exact ⟨F,fun i => hF (mem_range_self _)⟩

variable {p : Ideal (MvPolynomial σ ℂ)}

def evalPoint {w : Aff σ} (hw : w ∈ zeroLocus ℂ p) : (MvPolynomial σ ℂ ⧸ p) →+* ℂ :=
  Ideal.Quotient.lift _ (eval w) fun P hp => by rw [← aeval_eq_eval]; exact hw P hp

omit [Fintype σ] in
@[simp] theorem evalPoint_mk {w : Aff σ} (hw : w ∈ zeroLocus ℂ p) (P : MvPolynomial σ ℂ) :
    evalPoint hw (Ideal.Quotient.mk p P) = eval w P :=
  Ideal.Quotient.lift_mk _ _ _

omit [Fintype σ] in
/-- Each coordinate has a univariate equation with polynomial coefficients
in the free coordinates. Its top coefficient is a nonzero polynomial. -/
theorem coordinate_relation [p.IsPrime] (F : Family p) (i : σ) :
    ∃ (d : ℕ) (A : ℕ → MvPolynomial F.free ℂ), A d ≠ 0 ∧
    ∀ w ∈ zeroLocus ℂ p, ∑ j ∈ Finset.range (d + 1), eval (F.project w) (A j) * w i ^ j = 0 := by
  obtain ⟨R,hR,hzero⟩ := F.algebraic_coordinate F.equations_le le_rfl i
  have hcoef (j : ℕ) : ∃ D : MvPolynomial F.free ℂ,
      Ideal.Quotient.mk p (rename Subtype.val D) = (R.coeff j).val := by
    generalize R.coeff j = a
    obtain ⟨r,hm⟩ := a
    rw [Set.image_eq_range, Algebra.adjoin_range_eq_range_aeval, AlgHom.mem_range] at hm
    obtain ⟨D,hD⟩ := hm
    refine ⟨D,?_⟩
    rw [← Ideal.Quotient.mkₐ_eq_mk ℂ, ← aeval_coordinate, aeval_rename]
    exact hD
  choose A hA using hcoef
  refine ⟨R.natDegree,A,?_,?_⟩
  · intro hz
    apply Polynomial.leadingCoeff_ne_zero.mpr hR
    rw [← Polynomial.coeff_natDegree]
    apply Subtype.ext
    rw [← hA,hz,map_zero,map_zero]
    rfl
  intro w hw
  rw [Polynomial.aeval_eq_sum_range] at hzero
  have hr := congrArg (evalPoint hw) hzero
  rw [map_sum,map_zero] at hr
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) hr
  change _ = evalPoint hw ((R.coeff j).val * coordinate p i ^ j)
  rw [← hA, coordinate, map_mul, map_pow, evalPoint_mk, evalPoint_mk, eval_rename, eval_X]
  rfl

end SEAC.Dom
