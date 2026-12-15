import SEAC.FiniteRankSubsum
import SEAC.FiniteRankCoordinates
import SEAC.FlagImage

/-!
# A multiplicative relation produces finitely many character levels

No assumption relating the chosen rational space to the coefficient
field is needed to obtain the levels themselves.
-/

noncomputable section
namespace SEAC.FiniteRank
open MvPolynomial Geo
open scoped Classical

variable {ι : Type} [Fintype ι] {K : Flag.Base} {x y : ι → ℂ}

def pureWeight (d : ι →₀ ℕ) : ι → ℤ := fun i => d i

omit [Fintype ι] in
theorem pureWeight_inj : Function.Injective (pureWeight (ι := ι)) := by
  intro d e h
  ext i
  exact Int.ofNat_injective (congrFun h i)

def pureTerm (Q : MvPolynomial ι K) (d : ι →₀ ℕ) : Eqn K ι :=
  rename Sum.inr (monomial d (Q.coeff d))

def pureValue (Q : MvPolynomial ι K) (y : ι → ℂ) (d : ι →₀ ℕ) : ℂ :=
  algebraMap K ℂ (Q.coeff d) * Flag.rowMul y (pureWeight d)

theorem pure_eval (Q : MvPolynomial ι K) (x y : ι → ℂ) (d : ι →₀ ℕ) :
    aeval (Sum.elim x y) (pureTerm Q d) = pureValue Q y d := by
  rw [pureTerm,aeval_rename,aeval_monomial,Finsupp.prod_pow]
  simp only [Function.comp_apply,Sum.elim_inr,pureValue,Flag.rowMul,pureWeight,zpow_natCast]

theorem pure_sum (Q : MvPolynomial ι K) (y : ι → ℂ) :
    ∑ d ∈ Q.support, pureValue Q y d = aeval y Q := by
  conv_rhs => rw [Q.as_sum,map_sum]
  simp only [pureValue,Flag.rowMul,pureWeight,zpow_natCast,aeval_monomial,Finsupp.prod_pow]

theorem pure_relation (hy : ∀ i, y i ≠ 0) (hi : ¬ AlgebraicIndependent K y) :
    ∃ (Q : MvPolynomial ι K) (S : Finset (ι →₀ ℕ)), MinimalSum (pureValue Q y) S ∧
      ∃ d e : S, pureWeight d.val - pureWeight e.val ≠ 0 := by
  rw [algebraicIndependent_iff] at hi
  push Not at hi
  obtain ⟨Q,hQ,hn⟩ := hi
  have hs : Q.support.Nonempty := by
    by_contra! h
    exact hn (by rw [Q.as_sum,h,Finset.sum_empty])
  obtain ⟨S,hS,h⟩ := first_minimal hs ((pure_sum Q y).trans hQ)
  refine ⟨Q,S,h,?_⟩
  obtain ⟨d,hd⟩ := h.1
  by_contra! he
  have ht : S = {d} := by
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hd,fun e he' => ?_⟩
    exact pureWeight_inj (sub_eq_zero.mp (he ⟨e,he'⟩ ⟨d,hd⟩))
  have h0 := h.2.1
  rw [ht,Finset.sum_singleton,pureValue] at h0
  exact (mul_ne_zero ((map_ne_zero_iff _ (algebraMap K ℂ).injective).mpr
    (mem_support_iff.mp (hS hd))) (Flag.rowMul_ne hy _)) h0

variable [Nonempty ι] {A : Submodule ℚ ℂ}

theorem finite_levels (g : Gunaydin) (l : LaurentI) (hA : GoodSpace A)
    (hy : ∀ i, y i ≠ 0) (hi : ¬ AlgebraicIndependent K y) (x : ι → ℂ) :
    ∃ (P : Eqn K ι) (d e : ι →₀ ℕ) (T : Finset ℂ),
      OpenAt x y P ∧ pureWeight d - pureWeight e ≠ 0 ∧
        ∀ z, Candidate x y P z → (∀ i, z i ∈ A) →
          Flag.rowMul (Complex.exp ∘ z) (pureWeight d - pureWeight e) ∈ T := by
  obtain ⟨Q,S,hS,d,e,hde⟩ := pure_relation hy hi
  let _ : Nonempty S := hS.1.to_subtype
  obtain ⟨η,inst,a,ha⟩ := Pos.parameters hA
  let c : S → ℂ := fun i => algebraMap K ℂ (Q.coeff i.val)
  let m : S → ι → ℤ := fun i => pureWeight i.val
  let α := fun i => weights a (m i)
  obtain ⟨T,hT⟩ := constant_levels g l c α d e
  obtain ⟨P,hP,h⟩ := nondeg_open (x := x) (y := y) (fun i : S => pureTerm Q i.val)
    (by simpa only [pure_eval] using hS.nondeg)
  refine ⟨P,d.val,e.val,T,hP,hde,fun z hz hA' => ?_⟩
  obtain ⟨q,rfl⟩ := exists_coords ha z hA'
  have hn : Nondeg (fun i => c i * Complex.exp (phase (α i) q)) := by
    simpa only [pure_eval,pureValue,Flag.row_exp,c,m,α,weights_eq] using h _ _ hz.1 hz.2
  have he := hT q hn
  rw [Flag.row_exp,← weights_eq,weights_sub]
  exact he

end SEAC.FiniteRank
