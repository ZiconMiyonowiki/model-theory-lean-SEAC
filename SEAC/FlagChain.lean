import SEAC.FlagSplit
import SEAC.FlagImage

/-!
# Maximal flags through specified critical lattices
-/

noncomputable section
namespace SEAC.Flag
open Set Cardinal
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ]

variable {K : Base} {X Y : ι → ℂ} {U V W : Lattice ι} {b : ℕ}

theorem critical_bot (K : Base) (X Y : ι → ℂ) : Critical K X Y ⊥ := by
  refine ⟨sat_bot _,?_⟩
  rw [dim_bot,rank_bot,Nat.cast_zero]

theorem critical_top (h : dim K X Y ⊤ = Fintype.card ι) : Critical K X Y ⊤ := by
  refine ⟨sat_top _,?_⟩
  rwa [rank_top]

theorem Chain.trans (h : Chain K X Y b U V) (k : Chain K X Y b V W) :
    Chain K X Y b U W := by
  induction k with
  | refl => exact h
  | step _ hstep hgap ih => exact .step ih hstep hgap

theorem chain_between (hu : Critical K X Y U) (hv : Critical K X Y V)
    (he : U ≤ V) (hb : rank V ≤ rank U + b) : Chain K X Y b U V := by
  generalize hd : rank V - rank U = n
  induction n using Nat.strong_induction_on generalizing U V with
  | ind n ih =>
    rcases he.eq_or_lt with rfl|huv
    · exact .refl
    by_cases hm : ∃ W, Critical K X Y W ∧ U < W ∧ W < V
    · obtain ⟨W,hw,huw,hwv⟩ := hm
      have h1 := hu.1.rank_lt huw
      have h2 := hw.1.rank_lt hwv
      exact (ih (rank W - rank U) (by omega) hu hw huw.le (by omega) rfl).trans
        (ih (rank V - rank W) (by omega) hw hv hwv.le (by omega) rfl)
    · exact .step .refl ⟨hu,hv,huv,fun T ht h1 h2 => hm ⟨T,ht,h1,h2⟩⟩ hb

theorem chain_full (hd : dim K X Y ⊤ = Fintype.card ι) :
    Chain K X Y (Fintype.card ι) ⊥ ⊤ :=
  chain_between (critical_bot _ _ _) (critical_top hd) bot_le (by rw [rank_bot,rank_top,zero_add])

theorem short_of_small (hd : dim K X Y ⊤ = Fintype.card ι) (hn : Fintype.card ι ≤ 4) :
    ShortFlag K X Y :=
  chain_between (critical_bot _ _ _) (critical_top hd) bot_le (by
    rw [rank_bot,rank_top,zero_add]; exact hn)

theorem short_of_critical (hd : dim K X Y ⊤ = Fintype.card ι)
    (hn : Fintype.card ι ≤ 5) (hp : ProperCritical K X Y) : ShortFlag K X Y := by
  obtain ⟨W,hw,h0,h1⟩ := hp
  have h := chain_between (b := 4) (critical_bot _ _ _) hw bot_le (by rw [rank_bot]; omega)
  exact h.trans (chain_between hw (critical_top hd) le_top (by rw [rank_top]; omega))

end SEAC.Flag
