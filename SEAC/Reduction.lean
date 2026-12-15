import SEAC.Slice
import SEAC.Statement

/-!
# Reduction to configurations of rank n

The automorphism solving a sliced tuple fixes the enlarged field. It also
fixes the original parameters. In particular, the original unsliced tuple
still has its full rank after applying the automorphism.
-/

noncomputable section
namespace SEAC
open Geo EAC21 Cardinal
open scoped ENat

variable {n : ℕ} {V : Set (Ambient (Fin n))} {p : Ambient (Fin n)} {K : Geo.Base ℂ}
  {a : Aff (Fin n)}

/-- The numerical data retained after slicing. -/
structure Sliced (V : Set (Ambient (Fin n))) (L : Geo.Base ℂ) (p : Ambient (Fin n)) : Prop where
  point : p ∈ V
  add : ∀ m : Fin n → ℤ, m ≠ 0 → Transcendental L (addRow m p.1)
  mul : ∀ m : Fin n → ℤ, m ≠ 0 → Transcendental L (charRow m p.2)
  total : td L (Set.range p.1 ∪ Set.range p.2) = n
  additive : Measures (ringKrullDim (BaseRing (Prod.fst '' V))) (td L (Set.range p.1))
  image : ∀ (κ : Type) [Fintype κ] (M : κ → Fin n → ℤ), ∃ d : ℕ,
    pointDim (integerImage M '' V) = d ∧
      td L (Set.range (coords (integerImage M p))) = min (d : Cardinal) (n : Cardinal)

theorem trdeg_cast_le {m n : ℕ} :
    (m : WithBot ℕ∞) ≤ (n : WithBot ℕ∞) ↔ m ≤ n := by
  rw [← WithBot.coe_natCast, ← WithBot.coe_natCast, WithBot.coe_le_coe]
  exact_mod_cast Iff.rfl

theorem reslice (hn : 0 < n) (hv : EACOMA.Admissible V)
    (hk : Algebra.trdeg ℚ K < ℵ₀) (h : Computes V K p) :
    ∃ L : Geo.Base ℂ, K ≤ L ∧ Algebra.trdeg ℚ L < ℵ₀ ∧ Sliced V L p := by
  have hd : (n : Cardinal) ≤ td K (Set.range (coords p)) := by
    obtain ⟨d,hd,he⟩ := h.dimension
    have H := hv.rank.dimension
    rw [Fintype.card_fin, hd, trdeg_cast_le] at H
    rw [he]; exact_mod_cast H
  obtain ⟨L,hle,hL,H⟩ := cut_to (coords p) n hk hd
  let B := extend K (Set.range (coords p))
  have tr (c : ℂ) (hc : c ∈ B) (ht : Transcendental K c) : Transcendental L c := by
    have he := H {c} (Set.singleton_subset_iff.mpr hc)
    have hn' : (1 : Cardinal) ≤ n := by exact_mod_cast hn
    rw [td_single_one ht, min_eq_left hn'] at he
    exact fun ha => one_ne_zero (he.symm.trans (td_single_zero.mpr ha))
  refine ⟨L,hle,hL,h.point,?_,?_,?_,?_,?_⟩
  · intro m hm
    exact tr _ (B.sum_mem fun i _ => B.mul_mem (B.intCast_mem _)
      (left_mem K p ⟨i,rfl⟩)) (h.free_add m hm)
  · intro m hm
    exact tr _ (B.prod_mem fun i _ => B.toSubfield.zpow_mem (right_mem K p ⟨i,rfl⟩) _)
      (h.free_mul m hm)
  · rw [← coords_range, H _ (subset_extend _ _), min_eq_right hd]
  · have ha := td_bound K p.1
    rw [mk_fintype, Fintype.card_fin] at ha
    rw [H _ (left_mem K p), min_eq_left ha]
    exact h.additive
  · intro κ _ M
    obtain ⟨d,hd',he⟩ := h.images κ M
    exact ⟨d,hd',by rw [H _ (image_mem _ _ _), he]⟩

theorem strong_of_sliced (hn : 0 < n) (hv : EACOMA.Admissible V)
    (solve : ∀ (L : Geo.Base ℂ), Algebra.trdeg ℚ L < ℵ₀ → Set.range a ⊆ L →
      ∀ p, Sliced V L p → OrbitSolution L p a) :
    Strong V a := by
  apply strong_of_orbit hv
  intro K hk ha p h
  obtain ⟨L,hle,hL,hp⟩ := reslice hn hv hk h
  obtain ⟨σ,hσ,he⟩ := solve L hL (fun c hc => hle (ha hc)) p hp
  exact ⟨σ, fun c hc => hσ c (hle hc), he⟩

end SEAC
