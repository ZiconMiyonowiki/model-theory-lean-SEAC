import SEAC.Critical

/-!
# From geometric cases to three strict point problems

The endpoint ⊤ is always included. Adjacency requires that no intermediate
critical space can be inserted. Thus a flag with the stated adjacencies
is maximal among critical chains.
-/

noncomputable section
namespace SEAC
open Geo EAC21 Cardinal
open scoped ENat

variable {n : ℕ} {V : Set (Ambient (Fin n))} {p : Ambient (Fin n)} {K : Geo.Base ℂ}
  {P Q : Flag.QSpace (Fin n)} {a : Aff (Fin n)}

def Adjacent (V : Set (Ambient (Fin n))) (P Q : Flag.QSpace (Fin n)) : Prop :=
  Critical V P ∧ Critical V Q ∧ P < Q ∧
    ∀ R, Critical V R → P < R → R < Q → False

inductive Chain (V : Set (Ambient (Fin n))) (P : Flag.QSpace (Fin n)) :
    Flag.QSpace (Fin n) → Prop
  | refl : Chain V P P
  | step {Q R} : Chain V P Q → Adjacent V Q R →
      Module.finrank ℚ R ≤ Module.finrank ℚ Q + 4 → Chain V P R

def ShortFlag (V : Set (Ambient (Fin n))) : Prop := Chain V ⊥ ⊤

def Cases (V : Set (Ambient (Fin n))) : Prop :=
  n ≤ 3 ∨ n = 4 ∨ (n = 5 ∧ ProperCritical V) ∨
    additiveDimension V ≤ 2 ∨ additiveDimension V = n ∨ ShortFlag V

theorem Sliced.adjacent (h : Sliced V K p) (hv : EACOMA.Admissible V) :
    Adjacent V P Q ↔ Flag.QAdjacent K p.1 p.2 P Q := by
  unfold Adjacent Flag.QAdjacent
  simp_rw [h.critical hv]

theorem Sliced.chain (h : Sliced V K p) (hv : EACOMA.Admissible V) (c : Chain V P Q) :
    Flag.QChain K p.1 p.2 4 P Q := by
  induction c with
  | refl => exact .refl
  | step _ ha hb ih => exact .step ih ((h.adjacent hv).mp ha) hb

theorem Sliced.low (h : Sliced V K p) (hp : additiveDimension V ≤ 2) :
    Flag.adim K p.1 ≤ 2 := by
  obtain ⟨d,hd,he⟩ := h.base
  rw [hd] at hp
  have ht : d ≤ 2 := trdeg_cast_le.mp (by simpa using hp)
  rw [he]
  exact_mod_cast ht

theorem Sliced.dominant (h : Sliced V K p) (hp : additiveDimension V = n) :
    Flag.adim K p.1 = Fintype.card (Fin n) := by
  obtain ⟨d,hd,he⟩ := h.base
  have ht := hd.symm.trans hp
  have de : d = n := le_antisymm (trdeg_cast_le.mp ht.le) (trdeg_cast_le.mp ht.ge)
  rw [Fintype.card_fin,he,de]

theorem Sliced.cases (h : Sliced V K p) (hv : EACOMA.Admissible V) (c : Cases V) :
    Flag.QCases K p.1 p.2 := by
  rcases c with hu|hu|⟨hu,P,hc,h0,h1⟩|hp|hp|hf
  · exact .inl (by rw [Fintype.card_fin]; omega)
  · exact .inl (by rw [Fintype.card_fin]; omega)
  · exact .inr (.inl ⟨by rw [Fintype.card_fin,hu],P,(h.critical hv).mp hc,h0,by
      rw [Fintype.card_fin]; exact h1⟩)
  · exact .inr (.inr (.inr (.inl (h.low hp))))
  · exact .inr (.inr (.inr (.inr (h.dominant hp))))
  · exact .inr (.inr (.inl (h.chain hv hf)))

/-- All six cases with the arithmetic and strict inputs made explicit. -/
theorem strong_of_relative {P₀ : Submodule ℚ ℂ → Prop}
    (ext : Flag.RelativeExtensions P₀)
    (low : Flag.RelativePointInput P₀ (fun _ p => p ≤ 2))
    (full : Flag.RelativePointInput P₀ (fun n p => p = n))
    (four : Flag.RelativePointInput P₀ (fun n p => n = 4 ∧ p = 3))
    (hn : 0 < n) (hv : EACOMA.Admissible V) (ha : a ∈ torus _) (hc : Cases V) :
    Strong V a := by
  apply strong_of_sliced hn hv
  intro L hL hka q h
  exact Flag.relativeReduction ext low full four hL ha (fun i => hka ⟨i,rfl⟩) (h.nonzero hv)
    h.free (h.rotund hv) h.full (h.cases hv hc)

end SEAC
