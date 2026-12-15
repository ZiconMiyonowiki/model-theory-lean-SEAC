import SEAC.Subcases
import SEAC.Curve
import SEAC.FiniteRank

/-!
# Arbitrary additive curves and all blocks of ranks one and two

All published inputs appear as arguments in the final statements.
The finite-rank estimate is proved for the same A that was fixed by
the Schanuel base construction.
-/

noncomputable section
namespace SEAC
open EAC21 Geo Cardinal FiniteRank

theorem curve_points (g : Gunaydin) (l : LaurentII) : PointsUpTo 1 := by
  intro ι _ K A x y hK hc sc hA hy hf hs hd hn ha
  let _ := hc
  let _ : Nonempty ι := Fintype.card_pos_iff.mp hn
  rw [Nat.cast_one] at ha
  have he := le_antisymm ha (Cardinal.one_le_iff_pos.mpr (free_positive hf hn))
  exact Curve.generic_point sc hy hf hs hd he
    (cover_from_log g l hK hA (fun u hu => (sc.1 u hu).2) hy hf hs hd)

variable {n : ℕ} {V : Set (Ambient (Fin n))} {a : Aff (Fin n)}

/-- Arbitrary n, additive projection of dimension at most one. -/
theorem seac_curve (sc : Rel.SC) (g : Gunaydin) (l : LaurentII)
    (hn : 0 < n) (hv : EACOMA.Admissible V) (ha : a ∈ torus _)
    (hp : additiveDimension V ≤ 1) : Strong V a :=
  strong_of_adim sc (curve_points g l) hn hv ha (by simpa using hp)

/-- No additional hypotheses on the additive projection are needed in
ranks one and two, or on flags whose jumps have those ranks. -/
theorem seac_rank_two (sc : Rel.SC) (g : Gunaydin) (l : LaurentII)
    (hn : 0 < n) (hv : EACOMA.Admissible V) (ha : a ∈ torus _)
    (c : RankRange V 2) : Strong V a :=
  strong_of_rank sc (small_rank_points (curve_points g l)) hn hv ha c

theorem seac_le_two (sc : Rel.SC) (g : Gunaydin) (l : LaurentII)
    (hn : 0 < n) (h2 : n ≤ 2) (hv : EACOMA.Admissible V) (ha : a ∈ torus _) :
    Strong V a :=
  seac_rank_two sc g l hn hv ha (.inl h2)

theorem seac_three_critical (sc : Rel.SC) (g : Gunaydin) (l : LaurentII)
    (hn : n = 3) (hv : EACOMA.Admissible V) (ha : a ∈ torus _)
    (hc : ProperCritical V) : Strong V a :=
  seac_rank_two sc g l (by omega) hv ha (.inr (.inl ⟨by omega,hc⟩))

theorem seac_flag_jumps_le_two (sc : Rel.SC) (g : Gunaydin) (l : LaurentII)
    (hn : 0 < n) (hv : EACOMA.Admissible V) (ha : a ∈ torus _)
    (hc : BoundedChain V 2 ⊥ ⊤) : Strong V a :=
  seac_rank_two sc g l hn hv ha (.inr (.inr hc))

/-- Both end cases, for all positive ranks and all multiplicative translates. -/
theorem seac_ends (sc : Rel.SC) (g : Gunaydin) (l : LaurentII)
    (hn : 0 < n) (hv : EACOMA.Admissible V) (ha : a ∈ torus _)
    (hp : additiveDimension V = 1 ∨ additiveDimension V = n) : Strong V a :=
  hp.elim (fun h => seac_curve sc g l hn hv ha h.le) (seac_dominant sc hn hv ha)

end SEAC
