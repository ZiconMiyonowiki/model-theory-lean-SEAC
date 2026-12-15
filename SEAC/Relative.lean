import SEAC.Rel
import SEAC.Blocks

/-!
# From the tuple Schanuel theorem to the relative input

Only the tuple statement of Schanuel is used here. The choice of a
common subspace precedes all the exponential tuples.
-/

noncomputable section
namespace SEAC
open EAC21 Geo Cardinal

def GoodSpace (A : Submodule ℚ ℂ) : Prop := FiniteDimensional ℚ A ∧ Rel.tau ∈ A

theorem extensions (sc : Rel.SC) : Flag.RelativeExtensions GoodSpace := by
  intro F hF
  have : FinTrdeg ℚ F := finTrdeg_iff_trdeg.mpr hF
  obtain ⟨A,b,h⟩ := Rel.exists_base_over sc F (Set.finite_empty (α := ℂ))
  exact ⟨Rel.K A,A,h,finTrdeg_iff_trdeg.mp b.finite_K,
    ⟨fun _ hx => Rel.mem_K hx,by intro ι _ z; exact b.full z⟩,b.finite,b.mem_tau⟩

abbrev LowPoints := Flag.RelativePointInput GoodSpace (fun _ p => p ≤ 2)
abbrev DominantPoints := Flag.RelativePointInput GoodSpace (fun n p => p = n)
abbrev FourPoints := Flag.RelativePointInput GoodSpace (fun n p => n = 4 ∧ p = 3)

theorem strong_of_strict (sc : Rel.SC) (low : LowPoints) (full : DominantPoints)
    (four : FourPoints) {n : ℕ} {V : Set (Ambient (Fin n))} {a : Aff (Fin n)}
    (hn : 0 < n) (hv : EACOMA.Admissible V) (ha : a ∈ torus _) (hc : Cases V) :
    Strong V a :=
  strong_of_relative (extensions sc) low full four hn hv ha hc

end SEAC
