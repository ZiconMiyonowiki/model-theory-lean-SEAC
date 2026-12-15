import SEAC.Reduction
import SEAC.Flag

/-!
# Critical projections of a variety and of a sliced tuple

The dimensions on the variety side are ordinary Krull dimensions. We
adjoin the full space to the flag even when the original dimension is
above n. Proper critical projections always use the original dimension.
-/

noncomputable section
namespace SEAC
open Geo EAC21 Cardinal
open scoped ENat

variable {n : ℕ} {V : Set (Ambient (Fin n))} {p : Ambient (Fin n)} {K : Geo.Base ℂ}
  {P Q : Flag.QSpace (Fin n)}

/-- An integral basis of a rational row space can be chosen to have
independent rows over the rationals. -/
theorem rows (P : Flag.QSpace (Fin n)) :
    ∃ M : Fin (Module.finrank ℚ P) → Fin n → ℤ,
      LinearIndependent ℚ (fun j i => (M j i : ℚ)) ∧ Flag.rowSpace M = P := by
  obtain ⟨M,_,_,hm⟩ := Flag.rowSpace_basis P
  refine ⟨M,linearIndependent_iff_card_eq_finrank_span.mpr ?_,hm⟩
  change Fintype.card _ = Module.finrank ℚ (Flag.rowSpace M)
  rw [Fintype.card_fin,hm]

theorem Sliced.nonzero (h : Sliced V K p) (hv : EACOMA.Admissible V) : p.2 ∈ torus _ :=
  (hv.closed.1 h.point).2

theorem Sliced.free (h : Sliced V K p) : Flag.Free K p.1 p.2 :=
  fun m hm => ⟨h.add m hm,h.mul m hm⟩

theorem Sliced.full (h : Sliced V K p) :
    Flag.qDim K p.1 p.2 ⊤ = Fintype.card (Fin n) := by
  rw [Flag.qDim,Flag.integral_top,Flag.dim_top,Fintype.card_fin]
  exact h.total

theorem Sliced.projection (h : Sliced V K p) (hv : EACOMA.Admissible V)
    {κ : Type} [Fintype κ] (M : κ → Fin n → ℤ) :
    ∃ d : ℕ, pointDim (integerImage M '' V) = d ∧
      Flag.qDim K p.1 p.2 (Flag.rowSpace M) = min (d : Cardinal) n := by
  obtain ⟨d,hd,he⟩ := h.image _ M
  rw [coords_range] at he
  rw [Flag.qDim_matrix K _ (h.nonzero hv)]
  exact ⟨d,hd,he⟩

theorem Sliced.rotund (h : Sliced V K p) (hv : EACOMA.Admissible V) :
    Flag.QRotund K p.1 p.2 := by
  intro P
  obtain ⟨M,hi,hp⟩ := rows P
  obtain ⟨d,hd,he⟩ := h.projection hv M
  have hl := hv.rank _ M hi
  rw [Fintype.card_fin,hd,trdeg_cast_le] at hl
  have hu := P.finrank_le
  rw [Module.finrank_pi,Fintype.card_fin] at hu
  rw [hp] at he
  rw [he]
  exact le_min (by exact_mod_cast hl) (by exact_mod_cast hu)

/-- Dimension of the Zariski closure of the additive projection. -/
def additiveDimension (V : Set (Ambient (Fin n))) :=
  ringKrullDim (BaseRing (ZarClosure (Prod.fst '' V)))

theorem Sliced.base (h : Sliced V K p) :
    Measures (additiveDimension V) (Flag.adim K p.1) := by
  unfold additiveDimension BaseRing
  rw [ideal_zarClosure]
  exact h.additive

def Critical (V : Set (Ambient (Fin n))) (P : Flag.QSpace (Fin n)) : Prop :=
  P = ⊤ ∨ ∃ M : Fin (Module.finrank ℚ P) → Fin n → ℤ,
    Flag.rowSpace M = P ∧ pointDim (integerImage M '' V) = Module.finrank ℚ P

def ProperCritical (V : Set (Ambient (Fin n))) : Prop :=
  ∃ P : Flag.QSpace (Fin n), Critical V P ∧ 0 < Module.finrank ℚ P ∧
    Module.finrank ℚ P < n

theorem Sliced.critical (h : Sliced V K p) (hv : EACOMA.Admissible V) :
    Critical V P ↔ Flag.QCritical K p.1 p.2 P := by
  unfold Flag.QCritical
  have htop : Module.finrank ℚ (⊤ : Flag.QSpace (Fin n)) = n := by
    rw [finrank_top,Module.finrank_pi,Fintype.card_fin]
  constructor
  · rintro (rfl|⟨M,hp,hd⟩)
    · rw [htop,h.full,Fintype.card_fin]
    · obtain ⟨d,hd',he⟩ := h.projection hv M
      have heq : d = Module.finrank ℚ P := le_antisymm
        (trdeg_cast_le.mp (hd'.symm.trans hd).le)
        (trdeg_cast_le.mp (hd.symm.trans hd').le)
      have hu := P.finrank_le
      rw [Module.finrank_pi,Fintype.card_fin] at hu
      rw [hp,heq,min_eq_left (by exact_mod_cast hu : (Module.finrank ℚ P : Cardinal) ≤ n)] at he
      exact he
  · intro hc
    by_cases ht : P = ⊤
    · exact .inl ht
    have hu : Module.finrank ℚ P < n := by
      exact (Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr ht)).trans_eq htop
    obtain ⟨M,_,hp⟩ := rows P
    obtain ⟨d,hd,he⟩ := h.projection hv M
    rw [hp,hc] at he
    have heq : d = Module.finrank ℚ P := by
      by_cases e : d ≤ n
      · rw [min_eq_left (by exact_mod_cast e : (d : Cardinal) ≤ n)] at he
        exact_mod_cast he.symm
      · rw [min_eq_right (by exact_mod_cast (le_of_not_ge e) : (n : Cardinal) ≤ d)] at he
        exact ((ne_of_lt (show (Module.finrank ℚ P : Cardinal) < n by exact_mod_cast hu)) he).elim
    exact .inr ⟨M,hp,by rw [hd,heq]⟩

end SEAC
