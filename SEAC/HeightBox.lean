import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith

/-!
# A simultaneous integer approximation

To cut the unit interval into L pieces we first take the integer part
of L times a rational number. The quotient by L records its integer
part, and the residue modulo L records the piece. Euclidean division
works unchanged for negative entries.
-/

namespace SEAC.Height
open scoped Classical

def piece (M L : ℕ) (a : ℤ) : ℤ := (L * a / M) / L

def box (M L : ℕ) (hL : 0 < L) (a : ℤ) : Fin L :=
  ⟨((L * a / M) % L).toNat, by
    have hp : (0 : ℤ) < L := by omega
    have h := Int.emod_lt_of_pos (L * a / M) hp
    omega⟩

variable {M L : ℕ}

theorem piece_eq (M L : ℕ) (hL : 0 < L) (a : ℤ) :
    (L : ℤ) * a = M * (L * piece M L a + ((box M L hL a).val : ℤ)) + L * a % M := by
  have hp : (0 : ℤ) < L := by omega
  unfold box piece
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hp.ne'), Int.mul_ediv_add_emod,
    Int.mul_ediv_add_emod]

theorem same_box (hM : 0 < M) (hL : 0 < L) {a b : ℤ}
    (h : box M L hL a = box M L hL b) :
    (L : ℤ) * |M * (piece M L a - piece M L b) - (a-b)| < M := by
  have hM' : (0 : ℤ) < M := by omega
  have hL' : (0 : ℤ) < L := by omega
  have ha := piece_eq M L hL a
  have hb := piece_eq M L hL b
  rw [h] at ha
  have he : (L : ℤ) * (M * (piece M L a - piece M L b) - (a-b)) =
      (L : ℤ) * b % M - (L : ℤ) * a % M := by linarith
  have habs : (L : ℤ) * |M * (piece M L a - piece M L b) - (a-b)| =
      |(L : ℤ) * (M * (piece M L a - piece M L b) - (a-b))| := by
    rw [abs_mul,abs_of_pos hL']
  rw [habs, he]
  have h₁ := Int.emod_nonneg ((L : ℤ) * a) hM'.ne'
  have h₂ := Int.emod_nonneg ((L : ℤ) * b) hM'.ne'
  have h₃ := Int.emod_lt_of_pos ((L : ℤ) * a) hM'
  have h₄ := Int.emod_lt_of_pos ((L : ℤ) * b) hM'
  exact abs_lt.mpr ⟨by omega,by omega⟩

variable {ι : Type*} [Fintype ι]

theorem box_collision (m : ι → ℤ) (M L : ℕ) (hL : 0 < L) :
    ∃ a b : Fin (L ^ Fintype.card ι + 1), a ≠ b ∧
      ∀ i, box M L hL (a.val * m i) = box M L hL (b.val * m i) := by
  let f : Fin (L ^ Fintype.card ι + 1) → ι → Fin L :=
    fun k i => box M L hL (k.val * m i)
  have hn : Fintype.card (ι → Fin L) < Fintype.card (Fin (L ^ Fintype.card ι + 1)) := by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    exact Nat.lt_succ_self _
  obtain ⟨a,b,hab,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f hn
  exact ⟨a,b,hab,fun i => congrFun he i⟩

end SEAC.Height
