import SEAC.FlagSplit
import SEAC.FlagTransport

/-!
# Every adjacent critical quotient is strict in its relative field
-/

noncomputable section
namespace SEAC.Flag
open Set Cardinal
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ]

variable {K : Base} {X Y : ι → ℂ} {U V : Lattice ι} {f : Rows κ ι}

theorem add_cancel_nat {x y : Cardinal} {n : ℕ}
    (h : (n : Cardinal) + x ≤ n + y) : x ≤ y := by
  rw [add_comm _ x,add_comm _ y,Cardinal.add_nat_le_add_nat_iff] at h
  exact h

theorem add_cancel_nat_eq {x y : Cardinal} {n : ℕ}
    (h : (n : Cardinal) + x = n + y) : x = y :=
  le_antisymm (add_cancel_nat h.le) (add_cancel_nat h.ge)

theorem Adjacent.residual_rotund (ha : Adjacent K X Y U V) (hr : Rotund K X Y)
    (hy : ∀ i, Y i ≠ 0) (s : Split U V f) :
    Rotund (enlarge K (values X Y U)) (projA f X) (projM f Y) := by
  intro J hj
  have h := hr _ (s.saturated ha.2.1.1 hj)
  rw [s.rank_lift,Nat.cast_add,dim_extend K X hy,ha.1.2] at h
  exact add_cancel_nat h

theorem Adjacent.residual_top (ha : Adjacent K X Y U V)
    (hy : ∀ i, Y i ≠ 0) (s : Split U V f) :
    dim (enlarge K (values X Y U)) (projA f X) (projM f Y) ⊤ = Fintype.card κ := by
  have h := dim_extend K X hy U f ⊤
  rw [Submodule.map_top,s.join,ha.2.1.2,ha.1.2,s.rank_eq,Nat.cast_add] at h
  exact add_cancel_nat_eq h.symm

theorem Adjacent.residual_strict (ha : Adjacent K X Y U V) (hr : Rotund K X Y)
    (hy : ∀ i, Y i ≠ 0) (s : Split U V f) :
    Strict (enlarge K (values X Y U)) (projA f X) (projM f Y) := by
  refine ⟨ha.residual_rotund hr hy s,?_⟩
  rintro ⟨J,hj,h0,h1⟩
  have hc : Critical K X Y (U ⊔ J.map f) := by
    refine ⟨s.saturated ha.2.1.1 hj.1,?_⟩
    rw [dim_extend K X hy,hj.2,ha.1.2,s.rank_lift,Nat.cast_add]
  apply ha.2.2.2 _ hc
  · apply lt_of_le_of_ne le_sup_left
    intro he
    have := congrArg rank he
    rw [s.rank_lift] at this
    omega
  · apply lt_of_le_of_ne (s.lift_le J)
    intro he
    have := congrArg rank he
    rw [s.rank_lift,s.rank_eq] at this
    omega

theorem Adjacent.gap_pos (ha : Adjacent K X Y U V) (s : Split U V f) :
    0 < Fintype.card κ := by
  have h := ha.1.1.rank_lt ha.2.2.1
  rw [s.rank_eq] at h
  omega

end SEAC.Flag
