import SEAC.GridMinor
import Mathlib.Algebra.MvPolynomial.Degrees

/-!
# Perturbation of a polynomial zero set without increasing its degree

The polynomial on the exact grid need not be the same polynomial. Its
degree is bounded by the original degree and it is nonzero.
-/

noncomputable section
namespace SEAC.Grid
open MvPolynomial
open scoped Classical

variable {ι σ : Type} {D : ℕ}

abbrev Exps (ι : Type) (D : ℕ) := {s : ι →₀ ℕ // s.sum (fun _ n => n) ≤ D}

instance [Finite ι] : Fintype (Exps ι D) := by
  have hb : Set.Finite {s : ι →₀ ℕ | ∀ i, s i ≤ D} :=
    (Set.Finite.pi' fun _ => Set.finite_le_nat _).preimage DFunLike.coe_injective.injOn
  have ht : Set.Finite {s : ι →₀ ℕ | s.sum (fun _ n => n) ≤ D} := by
    refine hb.subset fun s hs i => ?_
    by_cases h : s i = 0
    · exact h.trans_le (Nat.zero_le _)
    exact (Finset.single_le_sum (f := fun i => s i) (fun _ _ => Nat.zero_le _)
      (Finsupp.mem_support_iff.mpr h)).trans hs
  exact ht.fintype

variable [Fintype ι]

def pack (c : Exps ι D → ℂ) : MvPolynomial ι ℂ := ∑ j, monomial j.val (c j)

theorem degree_pack (c : Exps ι D → ℂ) : (pack c).totalDegree ≤ D :=
  totalDegree_finsetSum_le fun j _ => (totalDegree_monomial_le _ _).trans j.property

theorem coeff_pack (c : Exps ι D → ℂ) (s : ι →₀ ℕ) :
    (pack c).coeff s = if hs : s.sum (fun _ n => n) ≤ D then c ⟨s,hs⟩ else 0 := by
  unfold pack
  rw [coeff_sum]
  simp only [coeff_monomial]
  split
  · next hs =>
    rw [Finset.sum_eq_single (⟨s,hs⟩ : Exps ι D)]
    · exact ite_eq_left rfl
    · exact fun j _ h => ite_eq_right fun he => h (Subtype.ext he)
    · simp
  · next hs =>
    exact Finset.sum_eq_zero fun j _ => ite_eq_right fun he : j.val = s => hs (he ▸ j.property)

theorem unpack {p : MvPolynomial ι ℂ} (hd : p.totalDegree ≤ D) :
    pack (fun j : Exps ι D => p.coeff j.val) = p := by
  ext s
  rw [coeff_pack]
  split
  · rfl
  · next hs =>
    exact (notMem_support_iff.mp fun h => hs ((le_totalDegree h).trans hd)).symm

theorem eval_pack (c : Exps ι D → ℂ) (x : σ → ι → ℂ) (a : σ) :
    eval (x a) (pack c) = (evaluate (fun j : Exps ι D => j.val) x).mulVec c a := by
  rw [pack,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [eval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),mul_comm]
  rfl

def Vanish (D : ℕ) (x : σ → ι → ℂ) : Prop :=
  ∃ p : MvPolynomial ι ℂ, p ≠ 0 ∧ p.totalDegree ≤ D ∧ ∀ a, eval (x a) p = 0

theorem vanish_iff (D : ℕ) (x : σ → ι → ℂ) :
    Vanish D x ↔ Dependent (fun j : Exps ι D => j.val) x := by
  constructor
  · rintro ⟨p,hp,hd,h⟩
    refine ⟨fun j => p.coeff j.val,?_,?_⟩
    · intro he
      apply hp
      rw [← unpack hd,he]
      simp [pack]
    · funext a
      rw [← eval_pack,unpack hd,h]
      rfl
  · rintro ⟨c,hc,he⟩
    refine ⟨pack c,?_,degree_pack c,fun a => by rw [eval_pack,he]; rfl⟩
    intro h
    apply hc
    funext j
    have hh := coeff_pack c j.val
    rw [h,dite_eq_left j.property] at hh
    exact hh.symm

theorem vanish_transfer (ι : Type) [Fintype ι] (D : ℕ) :
    ∃ (B : ℝ) (d : ℕ), 0 ≤ B ∧ ∀ R ε : ℝ, 1 ≤ R → 0 ≤ ε → B * R^d * ε < 1 →
      ∀ {σ : Type} [Finite σ] (x : σ → ι → ℤ) (z : σ → ι → ℂ),
      (∀ a i, ‖(x a i : ℂ)‖ ≤ R) → (∀ a i, ‖z a i‖ ≤ R) →
      (∀ a i, ‖(x a i : ℂ) - z a i‖ ≤ ε) →
      Vanish D z → Vanish D (fun a i => (x a i : ℂ)) := by
  simp_rw [vanish_iff]
  exact rank_transfer (fun j : Exps ι D => j.val)

end SEAC.Grid
