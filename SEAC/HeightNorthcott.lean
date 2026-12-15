import SEAC.HeightAbsolute

/-!
# Northcott finiteness for complex algebraic numbers of bounded degree

The denominator is bounded by the unnormalized multiplicative height.
The same bound applies at every infinite place. This reduces all fields
simultaneously to one finite pool of algebraic integers.
-/

noncomputable section
namespace SEAC.Height
open Set Polynomial NumberField _root_.Height
open scoped Classical IntermediateField


open IntermediateField

def quotientPool (D : ℕ) (B : ℝ) : Set ℂ :=
  ⋃ n ∈ Set.Iic (Nat.ceil B), (fun z : ℂ => z / (n : ℂ)) '' rootPool D (B * B)

theorem finite_quotientPool (D : ℕ) (B : ℝ) : (quotientPool D B).Finite :=
  (Set.finite_Iic (Nat.ceil B)).biUnion fun _ _ => (finite_rootPool _ _).image _

theorem mem_quotientPool {K : Type*} [Field K] [NumberField K]
    {D : ℕ} (hd : Module.finrank ℚ K ≤ D) {x : K} {B : ℝ} (hb : mulHeight₁ x ≤ B)
    (σ : K →+* ℂ) : σ x ∈ quotientPool D B := by
  obtain ⟨n,hn,hnb,hi⟩ := NumberField.exists_nat_le_mulHeight₁ x
  have h₁ := hnb.trans hb
  have h₂ : n ≤ Nat.ceil B := by exact_mod_cast h₁.trans (Nat.le_ceil B)
  have hB : 0 ≤ B := (mulHeight₁_pos x).le.trans hb
  apply Set.mem_iUnion₂.mpr
  refine ⟨n,h₂,σ ((n : K)*x),mem_rootPool hd hi (fun φ => ?_) σ,?_⟩
  · rw [map_mul,map_natCast,norm_mul,Complex.norm_natCast]
    exact mul_le_mul h₁ ((norm_le_mulHeight x φ).trans hb) (norm_nonneg _) hB
  · change σ ((n : K)*x) / (n : ℂ) = σ x
    rw [map_mul,map_natCast,mul_div_cancel_left₀ _ (by exact_mod_cast hn : (n : ℂ) ≠ 0)]

theorem northcott (D : ℕ) (B : ℝ) :
    {x : ℂ | IsAlgebraic ℚ x ∧ (minpoly ℚ x).natDegree ≤ D ∧
      absLogHeight₁ x ≤ B}.Finite := by
  apply (finite_quotientPool D (Real.exp (B * D))).subset
  rintro x ⟨ha,hd,hb⟩
  have : FiniteDimensional ℚ ℚ⟮x⟯ := adjoin.finiteDimensional ha.isIntegral
  have : NumberField ℚ⟮x⟯ := {}
  have hd' : Module.finrank ℚ ℚ⟮x⟯ ≤ D := (adjoin.finrank ha.isIntegral).le.trans hd
  have hb' : mulHeight₁ (AdjoinSimple.gen ℚ x) ≤ Real.exp (B * D) := by
    apply (Real.log_le_iff_le_exp (mulHeight₁_pos _)).mp
    rw [← logHeight₁_eq_log_mulHeight₁, ← abs_log_formula ha]
    exact mul_le_mul hb (by exact_mod_cast hd') (by positivity) ((absolute_nonneg ha).trans hb)
  exact mem_quotientPool hd' hb' ℚ⟮x⟯.val.toRingHom

theorem height_zero_iff_torsion {E : Type*} [Field E] [CharZero E]
    {x : E} (hx : x ≠ 0) (ha : IsAlgebraic ℚ x) :
    absLogHeight₁ x = 0 ↔ ∃ n : ℕ, 0 < n ∧ x ^ n = 1 := by
  constructor
  · intro h
    exact ⟨_,rootExponent_pos _, absolute_small hx ha le_rfl (h.trans_lt (absoluteGap_pos _))⟩
  · rintro ⟨_,hn,he⟩
    exact height_zero_of_torsion ha hn he

theorem bounded_torsion_exponent {E : Type*} [Field E] [CharZero E]
    {x : E} (ha : IsAlgebraic ℚ x) {D : ℕ} (hd : (minpoly ℚ x).natDegree ≤ D)
    {n : ℕ} (hn : 0 < n) (he : x ^ n = 1) : x ^ rootExponent D = 1 := by
  have hx : x ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne'] at he
    exact zero_ne_one he
  exact absolute_small hx ha hd ((height_zero_of_torsion ha hn he).trans_lt (absoluteGap_pos D))

end SEAC.Height
