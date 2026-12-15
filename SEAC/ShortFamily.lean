import SEAC.HeightShort
import SEAC.Combine
import SEAC.SlowLog

/-!
# A short exact relation for a family with arbitrary complex coefficients

The table of algebraic relations is finite. For each of its integral
bases the products are algebraic with controlled equations. A short
relation among those products lifts to an exact relation in the
original coordinates. No torsion conclusion is inferred solely from
algebraicity.
-/

noncomputable section
namespace SEAC.Pos
open Func

variable {ι κ : Type} [Fintype ι]

theorem equation_of_controlled {d H : ℕ} {x : ℂ} (h : Controlled H d x) :
    Height.Equation d (H : ℝ) x := by
  obtain ⟨p,hp,hd,hc,he⟩ := h
  refine ⟨p,hp,hd,fun j => ?_,he⟩
  have ha : ((p.coeff j).natAbs : ℝ) ≤ ((H : ℝ)+2)^d := by exact_mod_cast hc j
  simpa using ha

def HasRelation (y : ι → ℂ) := ∃ m, m ≠ 0 ∧ mon y m = 1

def HasShort (y : ι → ℂ) (r : ℕ) :=
  ∃ m, m ≠ 0 ∧ mon y m = 1 ∧ ∀ i, (m i).natAbs ≤ r

theorem HasShort.mono {y : ι → ℂ} {r s : ℕ} (h : HasShort y r) (hr : r ≤ s) :
    HasShort y s := by
  obtain ⟨m,hm,he,hc⟩ := h
  exact ⟨m,hm,he,fun i => (hc i).trans hr⟩

theorem short_basis (B : Finset (ι → ℤ)) (d : ℕ) :
    ∃ f : ℕ → ℕ, Slow f ∧ ∀ H : ℕ, 1 ≤ H → ∀ y : ι → ℂ, (∀ i, y i ≠ 0) →
      LinearIndependent ℤ (Subtype.val : B → ι → ℤ) →
      (∀ m, IsAlgebraic ℚ (mon y m) ↔ m ∈ Submodule.span ℤ (B : Set (ι → ℤ))) →
      (∀ b ∈ B, Controlled H d (mon y b)) → HasRelation y → HasShort y (f H) := by
  obtain ⟨k,_,hk⟩ := Height.short_relation d B
  let v := (Subtype.val : B → ι → ℤ)
  refine ⟨_,(Slow.const (factor v)).mul (polylog_slow k),?_⟩
  intro H hH y hy hi he hc hr
  obtain ⟨c,hn,hm,hb⟩ := hk H hH (fun j : B => mon y (v j)) (fun _ => mon_ne_zero hy _)
    (fun j => equation_of_controlled (hc _ j.property)) (has_basis_relation hy B he hr)
  refine ⟨combine v c,combine_ne hi hn,(combine_mon hy v c).trans hm,combine_bound v ?_⟩
  intro i
  have hu : ((c i).natAbs : ℝ) ≤ (polylog k H : ℝ) := by
    simpa using (hb i).trans (polylog_bound k H)
  exact_mod_cast hu

theorem short_family (P : Family κ) :
    ∃ f : ℕ → ℕ, Slow f ∧ ∀ H : ℕ, 1 ≤ H → ∀ (q : κ → ℚ) (y : ι → ℂ),
      HeightLE q H → (∀ i, y i ≠ 0) → (∀ i, IsRootIn P q (y i)) →
      HasRelation y → HasShort y (f H) := by
  obtain ⟨T,d,ht⟩ := basis_with (ι := ι) (fun p => IsAlgClosed.splits p) P
  choose f hf hs using fun B : Finset (ι → ℤ) => short_basis B d
  refine ⟨_,Slow.sup T f (fun i _ => hf i),?_⟩
  intro H hH q y hq hy he hr
  obtain ⟨B,hB,hi,hgen,hc⟩ := ht H q y hq hy he
  exact (hs B H hH y hy hi hgen hc hr).mono (Finset.le_sup (f := fun B => f B H) hB)

end SEAC.Pos
