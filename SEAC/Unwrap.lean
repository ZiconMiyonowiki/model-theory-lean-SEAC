import SEAC.Extra

/-!
# Recovering numerators and denominators from a short relation
-/

noncomputable section
namespace SEAC.Pos

theorem rat_size {m d : ℤ} (hd : d ≠ 0) {q : ℚ} (he : (d : ℚ) * q = (m : ℚ)) :
    q.num.natAbs ≤ m.natAbs ∧ q.den ≤ d.natAbs := by
  have h : q = Rat.divInt m d := by
    rw [Rat.divInt_eq_div,eq_div_iff (Int.cast_ne_zero.mpr hd),mul_comm,he]
  obtain ⟨k,hk,hk'⟩ := Rat.num_den_mk hd h
  have hn : 1 ≤ k.natAbs := Int.natAbs_pos.mpr (left_ne_zero_of_mul (hk' ▸ hd : k * q.den ≠ 0))
  constructor
  · rw [hk,Int.natAbs_mul]
    exact Nat.le_mul_of_pos_left _ hn
  · rw [hk',Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.le_mul_of_pos_left _ hn

variable {κ : Type} [Fintype κ] {u : κ → ℂ} {x : ℂ}
  {q : κ → ℚ} {r : ℚ} {m k : ℤ} {c : κ → ℤ}

theorem equal_coords (hi : LinearIndependent ℚ (line.mkQ ∘ u))
    (h : x = dot u q + r • Rel.tau)
    (he : m • x + Rel.row c u = k • Rel.tau) :
    (∀ j, (m : ℚ) * q j = ((-c j : ℤ) : ℚ)) ∧ (m : ℚ) * r = k := by
  have hmq : dot u (fun j => (m : ℚ) * q j) = m • dot u q := by
    simp only [dot, Finset.smul_sum, ← smul_smul, Int.cast_smul_eq_zsmul]
  have hmc : dot u (fun j => ((-c j : ℤ) : ℚ)) = - Rel.row c u := by
    simp only [dot,Int.cast_smul_eq_zsmul,neg_smul,Finset.sum_neg_distrib,Rel.row]
  have h' : dot u (fun j => (m : ℚ) * q j) + ((m : ℚ) * r) • Rel.tau =
      dot u (fun j => ((-c j : ℤ) : ℚ)) + (k : ℚ) • Rel.tau := by
    rw [hmq,hmc,← smul_smul,Int.cast_smul_eq_zsmul,Int.cast_smul_eq_zsmul,
      ← smul_add,← h,← he]
    abel
  obtain ⟨ha,hb⟩ := dot_eq_iff hi h'
  exact ⟨fun j => congrFun ha j,hb⟩

theorem unwrap (hi : LinearIndependent ℚ (line.mkQ ∘ u))
    (h : x = dot u q + r • Rel.tau) {N : ℕ}
    (hs : HasShort (Complex.exp ∘ extra x u) N) :
    Func.HeightLE q N ∧ r.den ≤ N ∧ ∃ (d : ℤ) (c : κ → ℤ) (k : ℤ),
      d.natAbs ≤ N ∧ (∀ j, (c j).natAbs ≤ N) ∧ r.num.natAbs ≤ k.natAbs ∧
      d • x + Rel.row c u = k • Rel.tau := by
  obtain ⟨v,hv,he,hb⟩ := hs
  obtain ⟨hd,k,hk⟩ := extra_unwrap hi hv he
  obtain ⟨hq,hr⟩ := equal_coords hi h hk
  obtain ⟨hn,hh⟩ := rat_size hd hr
  refine ⟨fun j => ?_,hh.trans (hb _),_,_,k,hb _,fun j => hb (.inr j),hn,hk⟩
  obtain ⟨he₁,he₂⟩ := rat_size hd (hq j)
  rw [Int.natAbs_neg] at he₁
  exact ⟨he₁.trans (hb (.inr j)),he₂.trans (hb _)⟩

end SEAC.Pos
