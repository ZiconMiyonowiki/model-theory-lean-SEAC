import SEAC.Obstructions
import SEAC.GridCandidates

/-!
# Simultaneous avoidance of possible directions and fixed levels

The lists can depend on the grid size. The bound on the size of a
solution is fixed before these lists are supplied.
-/

noncomputable section
namespace SEAC.Geo
open MvPolynomial Filter

variable {ι : Type} [Fintype ι] [Nonempty ι] {K : Base ℂ} {x y : ι → ℂ}

theorem avoid_bad (hK : Flag.FiniteBase K) (hf : Flag.Free K x y)
    (hs : Flag.Strict K x y) (hd : Flag.dim K x y ⊤ = Fintype.card ι)
    (ha : Flag.adim K x = Fintype.card ι) (hy : ∀ i, y i ≠ 0)
    {P : Eqn K ι} (hp : aeval (Sum.elim x y) P ≠ 0) (j : ι) :
    ∃ b D : ℕ, ∀ᶠ m : ℕ in atTop,
      ∀ (S : Finset (ι → ℚ)) (T : Finset ℂ), (S.card + T.card) * D < m →
        ∃ z, Candidate x y P z ∧ ‖z‖ ≤ ((m ^ b : ℕ) : ℝ) ∧
          (∀ v ∈ S, v ≠ 0 → ¬ models K x y (fun i => z i + (v i : ℂ)) (Complex.exp ∘ z)) ∧
          (Complex.exp (z j) ∈ K → Complex.exp (z j) ∉ T) := by
  classical
  obtain ⟨hx,halg⟩ := dominant_data hd ha
  obtain ⟨d,hd'⟩ := direction_equations hK hf hs hd halg
  obtain ⟨e,he'⟩ := level_equations hf halg j
  let D := max d e
  obtain ⟨b,hb⟩ := avoid_polynomials hx hy hp D
  refine ⟨b,D,?_⟩
  filter_upwards [hb] with m hm
  intro S T hc
  let U := S.erase 0
  have hn (i : U) : i.val ≠ 0 := (Finset.mem_erase.mp i.property).1
  choose f hfn hfd hft using fun i : U => hd' i.val (hn i)
  choose g hgn hgd hgt using fun i : T => he' i.val
  have hq : Fintype.card (U ⊕ T) * D < m := by
    rw [Fintype.card_sum,Fintype.card_coe,Fintype.card_coe]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right D
      (Nat.add_le_add_right (Finset.card_le_card (Finset.erase_subset _ _)) _)) hc
  obtain ⟨z,hz,hb',hw⟩ := hm (Sum.elim f g)
    (Sum.rec hfn hgn) (Sum.rec (fun i => (hfd i).trans (le_max_left _ _))
      (fun i => (hgd i).trans (le_max_right _ _))) hq
  refine ⟨z,hz,by simpa only [Nat.cast_pow] using hb',?_,?_⟩
  · intro v hv hne hmod
    let i : U := ⟨v,Finset.mem_erase.mpr ⟨hne,hv⟩⟩
    exact hw (.inl i) (hft i _ _ hz.1 hmod)
  · intro hj ht
    let i : T := ⟨_,ht⟩
    exact hw (.inr i) (hgt i _ _ hz.1 hj rfl)

end SEAC.Geo
