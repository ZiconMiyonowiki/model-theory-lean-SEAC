import SEAC.FiniteRankNormal
import SEAC.FiniteRankLinear

/-!
# Excluding nontrivial pure multiplicative scalings of a free strict tuple

Use powers of two. They preserve the generated field and produce an
infinite orbit whenever even one exponent is nonzero.
-/

noncomputable section
namespace SEAC.FiniteRank
open Set IntermediateField Geo
open scoped Classical

variable {ι : Type} [Fintype ι] {K : Flag.Base} {x y : ι → ℂ}

def twist (u : ι → ℤ) (y : ι → ℂ) : ι → ℂ := fun i => y i * (2 : ℂ) ^ u i

theorem scaling_transcendental {σ : ℂ ≃+* ℂ} (hσ : Flag.Fixes σ K)
    {z : ℂ} (hz : z ≠ 0) {d : ℤ} (hd : d ≠ 0) (he : σ z = z * (2 : ℂ) ^ d) :
    Transcendental K z := by
  rintro ⟨p,hp,h⟩
  let f := fun n : ℕ => z * (2 : ℂ) ^ (d * (n : ℤ))
  have hi : Function.Injective f := by
    intro m n hmn
    have heq := mul_left_cancel₀ hz (show z * (2 : ℂ) ^ (d * (m : ℤ)) =
      z * (2 : ℂ) ^ (d * (n : ℤ)) from hmn)
    have hr : (2 : ℝ) ^ (d * (m : ℤ)) = (2 : ℝ) ^ (d * (n : ℤ)) := by
      apply Complex.ofReal_injective
      simpa using heq
    have hd' := (zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective hr
    exact Int.ofNat_injective (mul_left_cancel₀ hd hd')
  have hf (n : ℕ) : Polynomial.aeval (f n) p = 0 := by
    induction n with
    | zero => simpa [f]
    | succ n ih =>
      have he' : f (n+1) = hσ.asAlg (f n) := by
        change f (n+1) = σ (f n)
        simp only [f,Nat.cast_add,Nat.cast_one,mul_add,mul_one,map_mul,he,map_zpow₀,
          map_ofNat]
        rw [zpow_add₀ (by norm_num : (2 : ℂ) ≠ 0)]
        ring
      rw [he',Polynomial.aeval_algHom_apply,ih,map_zero]
  apply (Set.infinite_range_of_injective hi)
  exact (p.aroots ℂ).toFinset.finite_toSet.subset
    (range_subset_iff.mpr fun n => Multiset.mem_toFinset.mpr (Polynomial.mem_aroots.mpr ⟨hp,hf n⟩))

omit [Fintype ι] in
theorem td_twist (K : Flag.Base) (x y : ι → ℂ) (u : ι → ℤ) :
    Flag.td K (range x ∪ range (twist u y)) = Flag.td K (range x ∪ range y) := by
  have h2 (S : Set ℂ) : (2 : ℂ) ∈ adjoin K S := by
    simp
  apply le_antisymm <;> apply Flag.td_le
  · rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact subset_adjoin _ _ (Or.inl (mem_range_self i))
    · exact mul_mem (subset_adjoin _ _ (Or.inr (mem_range_self i))) (zpow_mem (h2 _) _)
  · rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact subset_adjoin _ _ (Or.inl (mem_range_self i))
    · have h := subset_adjoin K (range x ∪ range (twist u y)) (Or.inr (mem_range_self i))
      have h₀ : (2 : ℂ) ^ u i ≠ 0 := zpow_ne_zero _ (by norm_num)
      have hh := div_mem h (zpow_mem (h2 _) (u i))
      simp only [twist,mul_div_cancel_right₀ _ h₀] at hh
      exact hh

def pairing (u m : ι → ℤ) : ℤ := ∑ i, m i * u i

theorem pairing_cast (u m : ι → ℤ) :
    (pairing u m : ℚ) = row m (fun i => (u i : ℚ)) := by
  simp [pairing,row]

theorem row_twist (u m : ι → ℤ) (y : ι → ℂ) :
    Flag.rowMul (twist u y) m = Flag.rowMul y m * (2 : ℂ) ^ pairing u m := by
  have ht (s : Finset ι) :
      (∏ i ∈ s, ((2 : ℂ) ^ u i) ^ m i) = (2 : ℂ) ^ (∑ i ∈ s, m i * u i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi,Finset.sum_insert hi,ih,
        zpow_add₀ (by norm_num : (2 : ℂ) ≠ 0),mul_comm (m i),zpow_mul]
  simp only [Flag.rowMul,twist,mul_zpow,Finset.prod_mul_distrib,ht,pairing]

theorem no_twist (hK : Flag.FiniteBase K) (hy : ∀ i, y i ≠ 0)
    (hf : Flag.Free K x y) (hs : Flag.Strict K x y)
    (hd : Flag.dim K x y ⊤ = Fintype.card ι) {u : ι → ℤ} (hu : u ≠ 0) :
    ¬ models K x y x (twist u y) := by
  intro h
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hu
  obtain ⟨σ,hσ,hx,hy'⟩ := Flag.Satisfies.orbit h hK
    ((td_twist K x y u).trans (Flag.dim_top _ _ _).symm)
  let v := fun i => (u i : ℚ)
  have hfix : ∀ t ∈ retained x y v, σ t = t := by
    rintro _ ((⟨m,_,rfl⟩|⟨m,hm,rfl⟩)|⟨j,rfl⟩)
    · rw [← Flag.rowAdd_map,hx]
    · have h0 : pairing u m = 0 := by
        exact_mod_cast ((pairing_cast u m).trans (show row m v = 0 from hm))
      rw [← Flag.rowMul_map,hy',row_twist,h0,zpow_zero,mul_one]
    · exact congrFun hx j
  exact scaling_transcendental (fixes_extend hσ hfix) (hy i) (d := u i) hi
    (congrFun hy' i) (retained_alg hf hs hd v i)

end SEAC.FiniteRank
