import SEAC.FlagReduce

/-!
# Which free strict blocks are needed?

Both additive dimension and additive codimension weakly decrease under
passing to an adjacent strict quotient. The rank bound is independent
of either of these monotonicities.
-/

noncomputable section
namespace SEAC.Flag
open Set Cardinal
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ]


open IntermediateField

variable {K : Base} {A : Submodule ℚ ℂ} {X Y : ι → ℂ}
variable {U V : Lattice ι} {f : Rows κ ι}
variable {eligible : ℕ → Cardinal → Prop} {b : ℕ}

omit [Fintype κ] in
theorem residual_le (K : Base) (X : ι → ℂ) (f : Rows κ ι) (T : Set ℂ) :
    adim (enlarge K T) (projA f X) ≤ adim K X := by
  apply (td_decrease K T _).trans
  apply td_le
  rintro _ ⟨i,rfl⟩
  exact rowAdd_mem (X := X) (fun j => subset_adjoin K (range X) (mem_range_self j)) _

theorem residual_codim (ha : Adjacent K X Y U V) (s : Split U V f) :
    adim K X + Fintype.card κ ≤ Fintype.card ι +
      adim (enlarge K (values X Y U)) (projA f X) := by
  obtain ⟨k,g,s'⟩ := ha.2.1.1.rows le_top
  have h := s'.add_le (K := K) (X := X) (T := addValues X V) Subset.rfl
  rw [add_top] at h
  have h' := s.add_le (K := K) (T := values X Y U) (fun _ hx => .inl hx)
  rw [show td K (values X Y U) = rank U from ha.1.2] at h'
  have h'' := h.trans (add_le_add h' (td_range_le _ _))
  have he := s'.rank_eq
  rw [rank_top,s.rank_eq] at he
  rw [he,Nat.cast_add,Nat.cast_add]
  apply (add_le_add h'' le_rfl).trans_eq
  ac_rfl

def Admissible (eligible : ℕ → Cardinal → Prop) (b n : ℕ) (p : Cardinal) : Prop :=
  ∀ k q, 0 < k → k ≤ b → q ≤ (k : Cardinal) → q ≤ p → p + k ≤ n + q → eligible k q

theorem Witness.advance_admissible (h : Witness K X Y U) (ha : Adjacent K X Y U V)
    (solve : StrictInput eligible) (sc : RelativeSC K A) (hK : FiniteBase K)
    (hy : ∀ i, Y i ≠ 0) (hf : Free K X Y) (hr : Rotund K X Y)
    (hb : rank V ≤ rank U + b)
    (ok : Admissible eligible b (Fintype.card ι) (adim K X)) :
    Witness K X Y V := by
  obtain ⟨σ,hσ,he⟩ := h
  obtain ⟨k,g,hg⟩ := ha.1.1.rows ha.2.2.1.le
  have hy' (i : ι) : (σ ∘ Y) i ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr (hy i)
  have ha' := ha.map hσ
  have hc : eligible (Fintype.card (Fin k))
      (adim (enlarge K (values (σ ∘ X) (σ ∘ Y) U)) (projA g (σ ∘ X))) := by
    rw [← hσ.adim_image X] at ok
    exact ok _ _ (ha'.gap_pos hg) (Nat.add_le_add_iff_left.mp (hg.rank_eq ▸ hb))
      (td_range_le _ _) (residual_le _ _ _ _) (residual_codim ha' hg)
  obtain ⟨τ,hτ,he'⟩ := ha'.advance hg solve sc hK hy' (hf.map hσ) (hr.map hσ) he hc
  exact ⟨σ.trans τ,hσ.comp hτ,he'⟩

theorem Chain.run_admissible (hc : Chain K X Y b U V) (h : Witness K X Y U)
    (solve : StrictInput eligible) (sc : RelativeSC K A) (hK : FiniteBase K)
    (hy : ∀ i, Y i ≠ 0) (hf : Free K X Y) (hr : Rotund K X Y)
    (ok : Admissible eligible b (Fintype.card ι) (adim K X)) :
    Witness K X Y V := by
  induction hc with
  | refl => exact h
  | step _ ha hb ih => exact ih.advance_admissible ha solve sc hK hy hf hr hb ok

theorem Chain.solve_bounded (hc : Chain K X Y b ⊥ ⊤)
    (solve : StrictInput (fun n _ => n ≤ b)) (sc : RelativeSC K A) (hK : FiniteBase K)
    (hy : ∀ i, Y i ≠ 0) (hf : Free K X Y) (hr : Rotund K X Y) :
    Solved K X Y :=
  (hc.run_admissible (witness_bot _ _ _) solve sc hK hy hf hr
    (fun _ _ _ h _ _ _ => h)).finish

theorem ShortFlag.solve_small (hc : ShortFlag K X Y)
    (solve : StrictInput (fun n _ => n ≤ 4)) (sc : RelativeSC K A) (hK : FiniteBase K)
    (hy : ∀ i, Y i ≠ 0) (hf : Free K X Y) (hr : Rotund K X Y) :
    Solved K X Y :=
  Chain.solve_bounded hc solve sc hK hy hf hr

theorem reduce_low (solve : StrictInput (fun _ p => p ≤ 2))
    (sc : RelativeSC K A) (hK : FiniteBase K)
    (hy : ∀ i, Y i ≠ 0) (hf : Free K X Y) (hr : Rotund K X Y)
    (hd : dim K X Y ⊤ = Fintype.card ι) (hp : adim K X ≤ 2) : Solved K X Y :=
  ((chain_full hd).run_admissible (witness_bot _ _ _) solve sc hK hy hf hr
    (fun _ _ _ _ _ h _ => h.trans hp)).finish

theorem reduce_full (solve : StrictInput (fun n p => p = n))
    (sc : RelativeSC K A) (hK : FiniteBase K)
    (hy : ∀ i, Y i ≠ 0) (hf : Free K X Y) (hr : Rotund K X Y)
    (hd : dim K X Y ⊤ = Fintype.card ι) (hp : adim K X = Fintype.card ι) :
    Solved K X Y := by
  apply Witness.finish
  apply (chain_full hd).run_admissible (eligible := fun n p => p = n)
    (witness_bot _ _ _) solve sc hK hy hf hr
  rw [hp]
  exact fun _ _ _ _ h _ h' => le_antisymm h (add_cancel_nat h')

theorem strictInputs (low : StrictInput (fun _ p => p ≤ 2))
    (full : StrictInput (fun n p => p = n))
    (four : StrictInput (fun n p => n = 4 ∧ p = 3)) : StrictInput BasicCases := by
  intro ι inst K X Y hK hy hf hs hd hn hc
  by_cases hl : adim K X ≤ 2
  · exact low K X Y hK hy hf hs hd hn hl
  by_cases hh : adim K X = Fintype.card ι
  · exact full K X Y hK hy hf hs hd hn hh
  have hb : Fintype.card ι ≤ 4 := hc.resolve_right (not_or.mpr ⟨hl,hh⟩)
  have hu : adim K X ≤ Fintype.card ι := td_range_le K X
  obtain ⟨k,hk⟩ := Cardinal.lt_aleph0.mp (hu.trans_lt natCast_lt_aleph0)
  have hl' : ¬ k ≤ 2 := by rw [hk] at hl; exact_mod_cast hl
  have hh' : k ≠ Fintype.card ι := by rw [hk] at hh; exact_mod_cast hh
  have hu' : k ≤ Fintype.card ι := by rw [hk] at hu; exact_mod_cast hu
  exact four K X Y hK hy hf hs hd hn ⟨by omega,by rw [hk,show k = 3 by omega]; norm_num⟩

end SEAC.Flag
