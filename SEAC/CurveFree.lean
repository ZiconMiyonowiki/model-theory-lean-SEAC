import SEAC.Ax

/-!
# Specializations of an additively free curve

Outside A to the n, a solution with all exponentials in K has
positive additive degree. On the curve this already forces equality
of the additive ideals, which excludes every nontrivial row in A.
-/

noncomputable section
namespace SEAC.Curve
open Set Cardinal MvPolynomial SEAC.Flag
open scoped Classical

variable {ι : Type} {K : Base} {A : Submodule ℚ ℂ} {X Y z y : ι → ℂ}

theorem additive_kernel (hz : Satisfies K X Y z y) :
    RingHom.ker (aeval (R := K) X) ≤ RingHom.ker (aeval (R := K) z) := by
  intro p hp
  rw [RingHom.mem_ker] at hp ⊢
  have h (x w : ι → ℂ) :
      aeval (Sum.elim x w) (rename Sum.inl p) = aeval x p := by
    rw [aeval_rename]
    rfl
  exact (h z y).symm.trans (hz _ ((h X Y).trans hp))

theorem positive_additive (sc : RelativeSC K A) (hy : ∀ i, Complex.exp (z i) ∈ K)
    (hn : ¬ ∀ i, z i ∈ A) : 1 ≤ td K (range z) := by
  obtain ⟨i,hi⟩ := not_forall.mp hn
  let w (_ : Unit) := z i
  have h0 : A.mkQ (z i) ≠ 0 := by
    rw [Ne,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact hi
  have hw : LinearIndependent ℚ (A.mkQ ∘ w) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    rw [Fintype.sum_unique] at hc
    exact (smul_eq_zero.mp hc).resolve_right h0
  have ht := sc.2 w hw
  rw [Fintype.card_unit,Nat.cast_one] at ht
  apply ht.trans
  apply td_le
  rintro _ (⟨_,rfl⟩|⟨_,rfl⟩)
  · exact IntermediateField.subset_adjoin K _ (mem_range_self i)
  · exact (IntermediateField.adjoin K (range z)).algebraMap_mem ⟨_,hy i⟩

variable [Fintype ι]

theorem independent_on_curve (hA : ∀ x ∈ A, x ∈ K) (hf : Free K X Y)
    (ha : adim K X = 1) (hz : Satisfies K X Y z y) (ht : 1 ≤ td K (range z)) :
    LinearIndependent ℚ (A.mkQ ∘ z) := by
  have h := additive_kernel hz
  have hk := kernel_eq_of_generic h (le_antisymm (ha.le.trans ht) (Ax.td_of_kernel_le h))
  apply independent_mod
  intro m hm
  by_contra hn
  let c : K := ⟨rowAdd z m,hA _ hm⟩
  let p : MvPolynomial ι K := (∑ i, C (m i : K) * MvPolynomial.X i) - C c
  have he (x : ι → ℂ) : aeval x p = rowAdd x m - rowAdd z m := by
    simp only [p,rowAdd,map_sub,map_sum,map_mul,aeval_C,aeval_X,map_intCast]
    rfl
  have hx : p ∈ RingHom.ker (aeval (R := K) X) := by
    rw [hk,RingHom.mem_ker,he,sub_self]
  rw [RingHom.mem_ker,he,sub_eq_zero] at hx
  apply (hf m hn).1
  rw [hx]
  exact isAlgebraic_algebraMap c

theorem low_rank_on_curve (sc : RelativeSC K A) (hf : Free K X Y) (ha : adim K X = 1)
    (hz : Satisfies K X Y z (Complex.exp ∘ z)) (hy : ∀ i, Complex.exp (z i) ∈ K)
    (hi : ¬ LinearIndependent ℚ (A.mkQ ∘ z)) : ∀ i, z i ∈ A := by
  by_contra hn
  exact hi (independent_on_curve (fun _ h => (sc.1 _ h).1) hf ha hz
    (positive_additive sc hy hn))

variable [IsAlgClosed K]

theorem generic_open (hy : ∀ i, Y i ≠ 0) (hf : Free K X Y) (hs : Strict K X Y)
    (hd : dim K X Y ⊤ = Fintype.card ι) (ha : adim K X = 1) :
    ∃ Q : MvPolynomial (ι ⊕ ι) K, aeval (Sum.elim X Y) Q ≠ 0 ∧
      ∀ z : ι → ℂ, Satisfies K X Y z (Complex.exp ∘ z) →
        aeval (Sum.elim z (Complex.exp ∘ z)) Q ≠ 0 →
      ∀ A : Submodule ℚ ℂ, RelativeSC K A → (¬ ∀ i, z i ∈ A) →
        LinearIndependent ℚ (A.mkQ ∘ z) ∧
        td K (range z ∪ range (Complex.exp ∘ z)) = Fintype.card ι := by
  obtain ⟨Q,hQ,h⟩ := Ax.uniform_all hy hf hs hd
  refine ⟨Q,hQ,fun z hz he A sc hn => ?_⟩
  exact (h z hz he A sc).resolve_right fun hb =>
    hn (low_rank_on_curve sc hf ha hz hb.2.1 hb.1)

end SEAC.Curve
