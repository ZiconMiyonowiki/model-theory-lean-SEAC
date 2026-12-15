import SEAC.FlagException

/-!
# The non-free residual block has rank one
-/

noncomputable section
namespace SEAC.Flag
open Set Cardinal
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ]

variable {K : Base} {X Y : ι → ℂ} {i : ι}

omit [Fintype ι] in
theorem rank_one_line (hi : ∀ j, j = i) {u : Row ι} (hu : u ≠ 0) :
    Pi.single i 1 ∈ line u := by
  have hn : u i ≠ 0 := fun h => hu (funext fun j => by rw [hi j]; exact h)
  refine ⟨u i,hn,1,?_⟩
  funext j
  rw [hi j]
  simp

theorem rank_one_fixed (hi : ∀ j, j = i) (h : ¬Free K X Y) :
    IsAlgebraic K (X i) ∨ IsAlgebraic K (Y i) := by
  by_contra! hn
  apply h
  intro u hu
  have h' := rank_one_line hi hu
  constructor
  · exact fun e => hn.1 (by simpa only [rowAdd_single] using line_add h' e)
  · exact fun e => hn.2 (by simpa only [rowMul_single] using line_mul h' e)

theorem rank_one_not_both (hi : ∀ j, j = i) (hd : dim K X Y ⊤ = 1) :
    ¬ (IsAlgebraic K (X i) ∧ IsAlgebraic K (Y i)) := by
  rintro ⟨hx,hy⟩
  have he : td K (range X ∪ range Y) = 0 := by
    apply td_eq_zero
    rintro _ (⟨j,rfl⟩|⟨j,rfl⟩)
    · rw [hi j]
      exact hx
    · rw [hi j]
      exact hy
  rw [dim_top,he] at hd
  exact zero_ne_one hd

variable {U V : Lattice ι} {f : Rows κ ι} {A : Submodule ℚ ℂ}

theorem Adjacent.solve_nonfree (ha : Adjacent K X Y U V) (s : Split U V f)
    (sc : RelativeSC K A) (hy : ∀ i, Y i ≠ 0) (hf : Free K X Y)
    (hr : Rotund K X Y) (h : Realized X Y U)
    (hn : ¬ Free (enlarge K (values X Y U)) (projA f X) (projM f Y)) :
    Solved (enlarge K (values X Y U)) (projA f X) (projM f Y) := by
  have h1 : Fintype.card κ = 1 := by
    have hpos := ha.gap_pos s
    have h2 : ¬ 1 < Fintype.card κ :=
      fun hh => hn ((ha.residual_strict hr hy s).free hh)
    omega
  obtain ⟨d,hd⟩ := Fintype.card_eq_one_iff.mp h1
  have htop := ha.residual_top hy s
  rw [h1,Nat.cast_one] at htop
  have hd' : (Pi.single d 1 : Row κ) ≠ 0 := by
    intro he
    have := congrFun he d
    simp at this
  obtain ⟨σ,hσ,he⟩ := realize_fixed (projM_ne f hy d) (rank_one_not_both hd htop)
    (rank_one_fixed hd hn)
    (fun _ ht => sc.fresh_pair hy hf ha.1 h (s.fresh hd') ht)
  exact ⟨σ,hσ,fun j => by rw [hd j]; exact he⟩

end SEAC.Flag
