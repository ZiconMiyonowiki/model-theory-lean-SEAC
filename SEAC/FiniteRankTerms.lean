import SEAC.FiniteRankSubsum
import SEAC.FiniteRankJoint
import SEAC.FiniteRankTwist

/-!
# Splitting an equation into terms and retaining minimal vanishing subsums

Multiple additive monomials are allowed to have the same multiplicative
exponent. This avoids any assumption about nonvanishing after collecting
coefficients.
-/

noncomputable section
namespace SEAC.FiniteRank
open MvPolynomial Geo
open scoped Classical

variable {ι : Type} [Fintype ι] {K : Flag.Base} {x y : ι → ℂ}

abbrev Exponent (ι : Type) := (ι ⊕ ι) →₀ ℕ

def term (Q : Eqn K ι) (d : Exponent ι) : Eqn K ι :=
  monomial d (Q.coeff d)

def value (Q : Eqn K ι) (x y : ι → ℂ) (d : Exponent ι) : ℂ :=
  aeval (Sum.elim x y) (term Q d)

def exponent (d : Exponent ι) (i : ι) : ℤ := d (.inr i)

def coefficient (Q : Eqn K ι) (d : Exponent ι) : MvPolynomial ι ℂ :=
  C (algebraMap K ℂ (Q.coeff d)) * ∏ i, X i ^ d (.inl i)

variable {Q : Eqn K ι} {S : Finset (Exponent ι)}

omit [Fintype ι] in
theorem value_sum (Q : Eqn K ι) (x y : ι → ℂ) :
    ∑ d ∈ Q.support, value Q x y d = aeval (Sum.elim x y) Q := by
  simp only [value,term,← map_sum,support_sum_monomial_coeff]

theorem value_eq (Q : Eqn K ι) (x y : ι → ℂ) (d : Exponent ι) :
    value Q x y d = eval x (coefficient Q d) * Flag.rowMul y (exponent d) := by
  simp only [value,term,aeval_monomial,Finsupp.prod_pow,Fintype.prod_sum_type,
    Sum.elim_inl,Sum.elim_inr,coefficient,map_mul,eval_C,map_prod,map_pow,eval_X,
    Flag.rowMul,exponent,zpow_natCast,mul_assoc]

def ofSubsum (Q : Eqn K ι) (S : Finset (Exponent ι)) (h : S.Nonempty) : Block ι where
  Term := S
  finite := inferInstance
  nonempty := h.to_subtype
  w := fun d => exponent d.val
  P := fun d => coefficient Q d.val

theorem valid_open (h : MinimalSum (value Q x y) S) :
    ∃ P : Eqn K ι, OpenAt x y P ∧ ∀ z, Candidate x y P z → (ofSubsum Q S h.1).valid z := by
  obtain ⟨P,hP,h⟩ := nondeg_open (x := x) (y := y) (fun d : S => term Q d.val) h.nondeg
  refine ⟨P,hP,fun z hz => ?_⟩
  have he : Nondeg (fun d : S => value Q z (Complex.exp ∘ z) d.val) := h _ _ hz.1 hz.2
  simp only [value_eq,Flag.row_exp] at he
  exact he

theorem value_twist (Q : Eqn K ι) (x y : ι → ℂ) (d : Exponent ι) (u : ι → ℤ) :
    value Q x (twist u y) d = value Q x y d * 2 ^ pairing u (exponent d) := by
  rw [value_eq,value_eq,row_twist,mul_assoc]

theorem transfer_subsum (h : MinimalSum (value Q x y) S) (u : ι → ℤ)
    (hu : ∀ i j : S, pairing u (exponent i.val - exponent j.val) = 0) :
    ∑ d ∈ S, value Q x (twist u y) d = 0 := by
  obtain ⟨j,hj⟩ := h.1
  have he (i) (hi : i ∈ S) : pairing u (exponent i) = pairing u (exponent j) := by
    rw [← sub_eq_zero]
    simpa only [pairing,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib] using
      hu ⟨i,hi⟩ ⟨j,hj⟩
  calc
    _ = ∑ d ∈ S, value Q x y d * 2 ^ pairing u (exponent j) := by
      exact Finset.sum_congr rfl fun i hi => by rw [value_twist,he i hi]
    _ = 0 := by rw [← Finset.sum_mul,h.2.1,zero_mul]

theorem integral_test {κ : Type} {w : κ → ι → ℤ}
    (h : ∀ u : ι → ℤ, (∀ k, pairing u (w k) = 0) → u = 0) : Separates w := by
  intro v hv
  obtain ⟨m,hm,u,he⟩ := Flag.common_denominator v
  have hu : u = 0 := h u (fun k => by
    have ht : (pairing u (w k) : ℚ) = 0 := by
      rw [pairing_cast]
      change row (w k) (Flag.ratRow u) = 0
      rw [← he]
      have hh : row (w k) ((m : ℚ) • v) = (m : ℚ) * row (w k) v := by
        simp [row,Finset.mul_sum,mul_left_comm]
      rw [hh,hv k,mul_zero]
    exact_mod_cast ht)
  rw [hu,map_zero] at he
  exact (smul_eq_zero.mp he).resolve_left (by exact_mod_cast hm)

end SEAC.FiniteRank
