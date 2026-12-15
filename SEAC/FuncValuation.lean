import SEAC.FuncClosure
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! Tests by ambient valuations. In one variable all nontrivial values
of nonzero linear factors are the same at a given valuation. -/

open Polynomial
noncomputable section
namespace SEAC.Func

variable {K : Subfield ℂ} {Γ : Type} [LinearOrderedCommGroupWithZero Γ]

def Trivial (v : Valuation ℂ Γ) (K : Subfield ℂ) : Prop :=
  ∀ a ∈ ac K, a ≠ (0 : ℂ) → v a = 1

/-- The converse follows by domination by a valuation ring, applied
to the relative integral closure inside the ambient field. -/
lemma valuation_criterion {x : ℂ} (hx : x ≠ 0) :
    x ∈ ac K ↔ ∀ V : ValuationSubring ℂ, Trivial V.valuation K → V.valuation x = 1 := by
  refine ⟨fun h V hv => hv x h hx, fun h => ?_⟩
  by_contra hbad
  obtain ⟨V, hle, hV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn
    (R := (integralClosure K ℂ).toSubring) (x := x) hbad
  apply hV ((V.valuation_le_one_iff x).mp (h V ?_).le)
  intro a ha ha0
  apply (V.valuation_eq_one_iff ⟨a, hle ha⟩).mp
  exact isUnit_iff_exists_inv.mpr ⟨⟨a⁻¹, hle ((ac K).inv_mem ha)⟩,
    Subtype.ext (mul_inv_cancel₀ ha0)⟩

lemma common_value {v : Valuation ℂ Γ} (hv : Trivial v K) (t : ℂ) :
    ∃ g : Γ, g ≠ 0 ∧ ∀ a ∈ ac K, t - a ≠ 0 → v (t - a) = 1 ∨ v (t - a) = g := by
  by_cases he : ∃ a ∈ ac K, t - a ≠ 0 ∧ v (t - a) ≠ 1
  · obtain ⟨a, ha, h0, h1⟩ := he
    refine ⟨v (t-a), (_root_.map_ne_zero v).mpr h0, fun b hb _ => ?_⟩
    by_cases hab : b = a
    · exact Or.inr (by rw [hab])
    have e : v (b-a) = 1 := hv _ ((ac K).sub_mem hb ha) (sub_ne_zero.mpr hab)
    rw [show t - b = t - a - (b - a) by abel]
    rcases lt_or_gt_of_ne h1 with hl | hl
    · exact Or.inl ((v.map_sub_eq_of_lt_right (hl.trans_eq e.symm)).trans e)
    · exact Or.inr (v.map_sub_eq_of_lt_left (e.trans_lt hl))
  exact ⟨1, one_ne_zero, fun a ha h0 => Or.inl (by_contra fun h => he ⟨a, ha, h0, h⟩)⟩

private lemma factors_value (v : Valuation ℂ Γ) {t : ℂ} {g : Γ}
    (s : Multiset ℂ) (h : ∀ a ∈ s, t - a ≠ 0 → v (t-a) = 1 ∨ v (t-a) = g)
    (h0 : (s.map (t - ·)).prod ≠ 0) :
    ∃ j ≤ s.card, v ((s.map (t - ·)).prod) = g ^ j := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | @cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons] at h0
    obtain ⟨j, hj, he⟩ := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
      (right_ne_zero_of_mul h0)
    rw [Multiset.map_cons, Multiset.prod_cons, map_mul, he, Multiset.card_cons]
    rcases h a (Multiset.mem_cons_self _ _) (left_ne_zero_of_mul h0) with e | e
    · exact ⟨j, hj.trans (Nat.le_succ _), by rw [e, one_mul]⟩
    · exact ⟨j+1, Nat.succ_le_succ hj, by rw [e, pow_succ']⟩

lemma common_powers (split : ∀ p : ℂ[X], p.Splits) {v : Valuation ℂ Γ} (hv : Trivial v K) (t : ℂ) :
    ∃ g : Γ, g ≠ 0 ∧ ∀ p : K[X], p.aeval t ≠ 0 →
      ∃ j ≤ p.natDegree, v (p.aeval t) = g ^ j := by
  obtain ⟨g, hg, he⟩ := common_value hv t
  refine ⟨g, hg, fun p hp => ?_⟩
  have e := (split (p.map (algebraMap K ℂ))).aeval_eq_prod_aroots t
  rw [e] at hp ⊢
  have hfac : ∀ a ∈ p.aroots ℂ, t - a ≠ 0 → v (t-a) = 1 ∨ v (t-a) = g := by
    intro a ha
    exact he a (mem_ac.mpr ⟨p, mem_aroots.mp ha⟩)
  obtain ⟨j, hj, hval⟩ := factors_value v _ hfac (right_ne_zero_of_mul hp)
  refine ⟨j, hj.trans ((card_roots' _).trans natDegree_map_le), ?_⟩
  rw [map_mul, hv (algebraMap K ℂ p.leadingCoeff) (le_ac K p.leadingCoeff.2) (left_ne_zero_of_mul hp), one_mul, hval]

end SEAC.Func
