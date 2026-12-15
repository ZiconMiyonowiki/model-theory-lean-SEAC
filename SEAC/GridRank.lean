import SEAC.GridBound
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Certifying the existence of a polynomial by square minors

A simultaneous vanishing condition on arbitrarily many rows can always
be tested using square determinants of a fixed size.
-/

noncomputable section
namespace SEAC.Grid
open Matrix

variable {σ ι : Type} [Fintype ι]

theorem singular [Finite σ] [DecidableEq ι] {M : Matrix σ ι ℂ}
    (h : ∀ r : ι → σ, (M.submatrix r id).det = 0) :
    ∃ v : ι → ℂ, v ≠ 0 ∧ M.mulVec v = 0 := by
  classical
  by_contra! hn
  have hi : Function.Injective M.mulVecLin := by
    intro a b he
    by_contra hne
    exact hn (a-b) (sub_ne_zero.mpr hne) (by
      change M.mulVecLin (a-b) = 0
      rw [map_sub,he, sub_self])
  have hr : M.rank = Fintype.card ι := by
    rw [rank, LinearMap.finrank_range_of_inj hi, Module.finrank_pi]
  obtain ⟨T,hT,he,ht⟩ := exists_linearIndependent ℂ (Set.range M.row)
  let := ((Set.finite_range M.row).subset hT).fintype
  have hcard : Fintype.card T = Fintype.card ι := by
    rw [← finrank_span_eq_card ht,Subtype.range_coe,he,← rank_eq_finrank_span_row,hr]
  let e := Fintype.equivOfCardEq hcard.symm
  choose r hr using fun i : ι => hT (e i).property
  have hl : LinearIndependent ℂ (M.submatrix r id).row := by
    change LinearIndependent ℂ (M.row ∘ r)
    rw [show M.row ∘ r = Subtype.val ∘ e from funext hr]
    exact ht.comp e e.injective
  exact ((M.submatrix r id).isUnit_iff_isUnit_det.mp
    (linearIndependent_row_iff_isUnit.mp hl)).ne_zero (h r)

theorem singular_iff [Finite σ] [DecidableEq ι] (M : Matrix σ ι ℂ) :
    (∃ v : ι → ℂ, v ≠ 0 ∧ M.mulVec v = 0) ↔
    ∀ r : ι → σ, (M.submatrix r id).det = 0 := by
  refine ⟨?_,singular⟩
  rintro ⟨v,hv,he⟩ r
  exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨v,hv,funext fun i => congrFun he (r i)⟩

end SEAC.Grid
