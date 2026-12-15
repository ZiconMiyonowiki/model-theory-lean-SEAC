import SEAC.PeriodBasis
import SEAC.ShortFamily

/-!
# A dependent coordinate and its independent support

We adjoin exactly one coordinate to the selected generators, so any
nonzero exact short relation has to involve that coordinate.
-/

noncomputable section
namespace SEAC.Pos
open Set Func

variable {κ : Type} [Fintype κ] {u : κ → ℂ} {x : ℂ}

def extra (x : ℂ) (u : κ → ℂ) := Sum.elim (fun _ : Unit => x) u

theorem row_extra (m : Unit ⊕ κ → ℤ) :
    Rel.row m (extra x u) = m (.inl ()) • x + Rel.row (m ∘ Sum.inr) u := by
  simp [Rel.row,extra,Fintype.sum_sum_type]

theorem mon_extra (m : Unit ⊕ κ → ℤ) :
    mon (Complex.exp ∘ extra x u) m =
      Complex.exp (m (.inl ()) • x + Rel.row (m ∘ Sum.inr) u) := by
  rw [← row_extra,Rel.exp_row]
  rfl

theorem extra_relation {q : κ → ℚ} {r : ℚ} (h : x = dot u q + r • Rel.tau) :
    HasRelation (Complex.exp ∘ extra x u) := by
  let b := extra Rel.tau u
  have hm : x ∈ Submodule.span ℚ (range b) := by
    apply (Submodule.mem_span_range_iff_exists_fun ℚ).mpr
    refine ⟨Sum.elim (fun _ : Unit => r) q, ?_⟩
    rw [h]
    simp [b,extra,dot,Fintype.sum_sum_type,add_comm]
  obtain ⟨d,hd,m,he⟩ := Rel.integral_row b hm
  let c : Unit ⊕ κ → ℤ := Sum.elim (fun _ => d) (fun j => -m (.inr j))
  have hc : c ≠ 0 := by
    intro h0
    have hh : (d : ℤ) = 0 := congrFun h0 (.inl ())
    omega
  refine ⟨c,hc,?_⟩
  rw [mon_extra]
  have hneg : Rel.row (c ∘ Sum.inr) u = -Rel.row (m ∘ Sum.inr) u := by
    simp [Rel.row,c,Finset.sum_neg_distrib]
  rw [hneg]
  change Complex.exp ((d : ℤ) • x + _) = 1
  unfold b at he
  rw [he,row_extra,add_neg_cancel_right,zsmul_eq_mul,Complex.exp_int_mul,Rel.exp_tau,one_zpow]

theorem extra_unwrap {m : Unit ⊕ κ → ℤ}
    (hi : LinearIndependent ℚ (line.mkQ ∘ u)) (hm : m ≠ 0)
    (he : mon (Complex.exp ∘ extra x u) m = 1) :
    m (.inl ()) ≠ 0 ∧ ∃ k : ℤ,
      m (.inl ()) • x + Rel.row (m ∘ Sum.inr) u = k • Rel.tau := by
  rw [mon_extra,Complex.exp_eq_one_iff] at he
  obtain ⟨k,hk⟩ := he
  have hrow : m (.inl ()) • x + Rel.row (m ∘ Sum.inr) u = k • Rel.tau := by
    rw [zsmul_eq_mul Rel.tau]
    exact hk
  refine ⟨fun h0 => hm ?_,k,hrow⟩
  have ht : k • Rel.tau ∈ line := zsmul_mem (Submodule.subset_span (mem_singleton _)) _
  rw [h0,zero_smul,zero_add] at hrow
  have hu := (Rel.rows_iff _ _).mp hi (m ∘ Sum.inr) (hrow.symm ▸ ht)
  funext i
  rcases i with (_|j)
  · exact h0
  · exact congrFun hu j

end SEAC.Pos
