import SEAC.FiniteRankLists
import SEAC.FiniteRankFamily
import SEAC.FiberOpen

/-!
# Uniform finite fibres over the multiplicative coordinates
-/

noncomputable section
namespace SEAC.FiniteRank
open Geo MvPolynomial Set
open scoped Classical

variable {ι : Type} [Fintype ι] {K : Flag.Base} {x y : ι → ℂ}

theorem dimension_of_independent (hi : AlgebraicIndependent K y) :
    Flag.adim K y = Fintype.card ι := by
  let L := IntermediateField.adjoin K (range y)
  let u : ι → L := fun i => ⟨y i,IntermediateField.subset_adjoin _ _ (mem_range_self i)⟩
  have hu : AlgebraicIndependent K u := AlgebraicIndependent.of_comp L.val hi
  exact le_antisymm (Flag.td_range_le _ _)
    ((Cardinal.mk_fintype ι).symm.le.trans hu.cardinalMk_le_trdeg)

theorem additive_algebraic (hi : AlgebraicIndependent K y)
    (hd : Flag.dim K x y ⊤ = Fintype.card ι) :
    ∀ i, IsAlgebraic (Algebra.adjoin K (range y)) (x i) := by
  have hd' : Flag.dim K y x ⊤ = Fintype.card ι := by
    rw [Flag.dim_top,union_comm,← Flag.dim_top]
    exact hd
  exact (dominant_data hd' (dimension_of_independent hi)).2

def reverseEqn (P : Eqn K ι) : Eqn K ι := rename (Equiv.sumComm ι ι) P

omit [Fintype ι] in
theorem reverse_eval (P : Eqn K ι) (z w : ι → ℂ) :
    aeval (Sum.elim z w) (reverseEqn P) = aeval (Sum.elim w z) P := by
  rw [reverseEqn,aeval_rename]
  have he : Sum.elim z w ∘ Equiv.sumComm ι ι = Sum.elim w z := by
    ext i
    cases i <;> rfl
  rw [he]

theorem bounded_fibers (hi : AlgebraicIndependent K y)
    (hd : Flag.dim K x y ⊤ = Fintype.card ι) :
    ∃ (Q : Eqn K ι) (F : (ι → ℂ) → Finset (ι → ℂ)) (d : ℕ),
      OpenAt x y Q ∧ (∀ w, (F w).card ≤ d) ∧
        ∀ z w, models K x y z w → OpenAt z w Q → z ∈ F w := by
  choose p hp he using fun i => fiber_equation (additive_algebraic hi hd i)
  choose q hq ht using fun i => fiber_open (y := x) (hp i)
  let F := fun w => Fintype.piFinset (fun i => (atBase (p i) w).roots.toFinset)
  refine ⟨reverseEqn (∏ i, q i),F,∏ i, (p i).natDegree,?_,fun w => ?_,fun z w hm ho => ?_⟩
  · rw [OpenAt,reverse_eval]
    exact open_all q hq
  · unfold F
    rw [Fintype.card_piFinset]
    exact Finset.prod_le_prod fun i _ => (Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans Polynomial.natDegree_map_le)
  · rw [OpenAt,reverse_eval] at ho
    refine Fintype.mem_piFinset.mpr (fun i => Multiset.mem_toFinset.mpr ?_)
    refine (Polynomial.mem_roots (ht i w z (open_each (P := q) ho i))).mpr ?_
    change (atBase (p i) w).eval (z i) = 0
    rw [← eval_fiberEqn,← reverse_eval]
    apply hm
    rw [reverse_eval,eval_fiberEqn]
    exact he i

variable [Nonempty ι] {A : Submodule ℚ ℂ}

theorem dominant (g : Gunaydin) (l : LaurentII) (hK : Flag.FiniteBase K)
    (hA : GoodSpace A) (hy : ∀ i, y i ≠ 0) (hf : Flag.Free K x y)
    (hs : Flag.Strict K x y) (hd : Flag.dim K x y ⊤ = Fintype.card ι)
    (hi : AlgebraicIndependent K y) :
    ∃ (P : Eqn K ι) (T : ℕ → Finset (ι → ℂ)), OpenAt x y P ∧ Polylog (fun R => (T R).card) ∧
      ∀ (R : ℕ) z, Candidate x y P z → (∀ i, z i ∈ A) → ‖z‖ ≤ R → z ∈ T R := by
  obtain ⟨J,inst,b,P,hP,hb,h⟩ := support_family hK hy hf hs hd
  obtain ⟨S,hS,h'⟩ := multiplicative_lists g l hA hb
  obtain ⟨Q,F,d,hQ,hF,hQ'⟩ := bounded_fibers hi hd
  refine ⟨P*Q,fun R => (S R).biUnion F,?_,?_,fun R z hz ha hr => ?_⟩
  · rw [OpenAt,map_mul]
    exact mul_ne_zero hP hQ
  · apply (hS.mul_const d).mono
    intro R
    refine Finset.card_biUnion_le.trans ?_
    simpa using (Finset.sum_le_sum (s := S R) (fun w _ => hF w))
  · obtain ⟨hm,ho⟩ := hz
    rw [map_mul,mul_ne_zero_iff] at ho
    exact Finset.mem_biUnion.mpr ⟨Complex.exp ∘ z,h' R z (h z ⟨hm,ho.1⟩) ha hr,
      hQ' z _ hm ho.2⟩

end SEAC.FiniteRank
