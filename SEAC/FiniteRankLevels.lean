import SEAC.FiniteRankPure

/-!
# Removing finitely many multiplicative levels on a principal open
-/

noncomputable section
namespace SEAC.FiniteRank
open MvPolynomial Geo
open scoped Classical

variable {ι : Type} [Fintype ι] {K : Flag.Base} {x y : ι → ℂ}

def levelEq (d e : ι →₀ ℕ) (c : K) : Eqn K ι :=
  rename Sum.inr (monomial d 1) - C c * rename Sum.inr (monomial e 1)

theorem level_eval (d e : ι →₀ ℕ) (c : K) (x : ι → ℂ) (hy : ∀ i, y i ≠ 0) :
    aeval (Sum.elim x y) (levelEq d e c) =
      (Flag.rowMul y (pureWeight d - pureWeight e) - c) * Flag.rowMul y (pureWeight e) := by
  rw [sub_mul,← Flag.rowMul_add hy,sub_add_cancel]
  simp only [levelEq,map_sub,map_mul,aeval_C,aeval_rename,aeval_monomial,
    Finsupp.prod_pow,Function.comp_apply,Sum.elim_inr,map_one,one_mul,
    Flag.rowMul,pureWeight,zpow_natCast]
  rfl

theorem remove_levels (K : Flag.Base) (d e : ι →₀ ℕ) (T : Finset ℂ) (x : ι → ℂ)
    (hy : ∀ i, y i ≠ 0)
    (ht : ∀ c : K, (c : ℂ) ∈ T → Flag.rowMul y (pureWeight d - pureWeight e) ≠ c) :
    ∃ P : Eqn K ι, OpenAt x y P ∧ ∀ z w, (∀ i, w i ≠ 0) → OpenAt z w P →
      Flag.rowMul w (pureWeight d - pureWeight e) ∈ K →
      Flag.rowMul w (pureWeight d - pureWeight e) ∉ T := by
  have hS : Set.Finite {c : K | (c : ℂ) ∈ T} :=
    T.finite_toSet.preimage Subtype.val_injective.injOn
  let S := hS.toFinset
  let Q := fun c : S => levelEq d e c.val
  refine ⟨∏ c, Q c,open_all _ ?_,fun z w hw ho hK hb => ?_⟩
  · intro c
    unfold Q
    rw [OpenAt,level_eval d e _ _ hy]
    exact mul_ne_zero (sub_ne_zero.mpr (ht _ (hS.mem_toFinset.mp c.property)))
      (Flag.rowMul_ne hy _)
  · let u : K := ⟨_,hK⟩
    let c : S := ⟨u,hS.mem_toFinset.mpr hb⟩
    have he := open_each (P := Q) ho c
    unfold Q at he
    rw [OpenAt,level_eval d e _ _ hw] at he
    exact he (by rw [show (c.val : ℂ) = Flag.rowMul w (pureWeight d - pureWeight e) by rfl,
      sub_self,zero_mul])

variable [Nonempty ι] {A : Submodule ℚ ℂ}

/-- The field-valued variant needs only that the actual candidate's
exponentials belong to the coefficient field. -/
theorem dependent (g : Gunaydin) (l : LaurentI) (hA : GoodSpace A)
    (hy : ∀ i, y i ≠ 0) (hf : Flag.Free K x y) (hi : ¬ AlgebraicIndependent K y) :
    ∃ P : Eqn K ι, OpenAt x y P ∧
      ∀ z, Candidate x y P z → (∀ i, z i ∈ A) → (∀ i, Complex.exp (z i) ∈ K) → False := by
  obtain ⟨P,d,e,T,hP,hd,h⟩ := finite_levels g l hA hy hi x
  have ht (c : K) (_ : (c : ℂ) ∈ T) : Flag.rowMul y (pureWeight d - pureWeight e) ≠ c := by
    intro he
    apply (hf _ hd).2
    rw [he]
    exact isAlgebraic_algebraMap c
  obtain ⟨Q,hQ,h'⟩ := remove_levels K d e T x hy ht
  refine ⟨P*Q,?_,fun z hz ha hk => ?_⟩
  · rw [OpenAt,map_mul]
    exact mul_ne_zero hP hQ
  · obtain ⟨hm,ho⟩ := hz
    rw [map_mul,mul_ne_zero_iff] at ho
    exact h' z (Complex.exp ∘ z) (fun _ => Complex.exp_ne_zero _) ho.2
      (Flag.rowMul_mem (Y := Complex.exp ∘ z) hk _) (h z ⟨hm,ho.1⟩ ha)

end SEAC.FiniteRank
