import SEAC.Dominant

/-!
# Small additive dimensions and shorter critical flags

Any solution of the strict blocks up to additive dimension d combines
with the dominant case to give all blocks of rank at most d + 1.
-/

noncomputable section
namespace SEAC
open EAC21 Geo Cardinal
open scoped ENat

variable {n b d : ℕ} {V : Set (Ambient (Fin n))} {p : Ambient (Fin n)}
  {K : Geo.Base ℂ} {a : Aff (Fin n)} {P Q : Flag.QSpace (Fin n)}

theorem free_positive {ι : Type} [Fintype ι] {x y : ι → ℂ}
    (hf : Flag.Free K x y) (hn : 0 < Fintype.card ι) : 0 < Flag.adim K x := by
  classical
  obtain ⟨j⟩ := Fintype.card_pos_iff.mp hn
  have h : Pi.single j (1 : ℤ) ≠ (0 : ι → ℤ) := by
    intro he
    simpa using congrFun he j
  have ht : Transcendental K (x j) := by
    simpa only [Flag.rowAdd_single] using (hf _ h).1
  exact pos_iff_ne_zero.mpr (Flag.td_nonzero (Set.mem_range_self j) ht)

abbrev PointsUpTo (d : ℕ) :=
  Flag.RelativePointInput GoodSpace (fun _ p => p ≤ d)

theorem small_rank_points (lo : PointsUpTo d) :
    Flag.RelativePointInput GoodSpace (fun k _ => k ≤ d + 1) := by
  intro ι _ L A x y hL hc sc hA hy hf hs hd hn he
  by_cases hl : Flag.adim L x ≤ d
  · exact lo L A x y hL hc sc hA hy hf hs hd hn hl
  apply dominant_points L A x y hL hc sc hA hy hf hs hd hn
  have h : Flag.adim L x ≤ Fintype.card ι := Flag.td_range_le L x
  obtain ⟨k,hk⟩ := Cardinal.lt_aleph0.mp (h.trans_lt natCast_lt_aleph0)
  rw [hk] at hl h ⊢
  have hle : k ≤ Fintype.card ι := by exact_mod_cast h
  have hgt : ¬ k ≤ d := by exact_mod_cast hl
  exact_mod_cast (show k = Fintype.card ι by omega)

theorem strong_of_adim (sc : Rel.SC) (lo : PointsUpTo d)
    (hn : 0 < n) (hv : EACOMA.Admissible V) (ha : a ∈ torus _)
    (hp : additiveDimension V ≤ d) : Strong V a := by
  apply strong_of_sliced hn hv
  intro L hL hka q h
  obtain ⟨k,hk,he⟩ := h.base
  have hu : Flag.adim L q.1 ≤ d := by
    rw [hk] at hp
    rw [he]
    exact_mod_cast trdeg_cast_le.mp hp
  apply h.solve (eligible := fun p => p ≤ d) hv (extensions sc) hL ha hka hu
  intro M A x y hsc hm hy hf hr hd hsmall
  exact ((Flag.chain_full hd).run_admissible (Flag.witness_bot _ _ _)
    (lo.strict (extensions sc)) hsc hm hy hf hr (fun _ _ _ _ _ h _ => h.trans hsmall)).finish

/-- A saturated chain with all adjacent jumps bounded by b. -/
inductive BoundedChain (V : Set (Ambient (Fin n))) (b : ℕ) (P : Flag.QSpace (Fin n)) :
    Flag.QSpace (Fin n) → Prop
  | refl : BoundedChain V b P P
  | step {Q R} : BoundedChain V b P Q → Adjacent V Q R →
      Module.finrank ℚ R ≤ Module.finrank ℚ Q + b → BoundedChain V b P R

theorem Sliced.bounded (h : Sliced V K p) (hv : EACOMA.Admissible V)
    (c : BoundedChain V b P Q) : Flag.QChain K p.1 p.2 b P Q := by
  induction c with
  | refl => exact .refl
  | step _ ha hb ih => exact .step ih ((h.adjacent hv).mp ha) hb

def RankRange (V : Set (Ambient (Fin n))) (b : ℕ) : Prop :=
  n ≤ b ∨ (n ≤ b + 1 ∧ ProperCritical V) ∨ BoundedChain V b ⊥ ⊤

theorem Sliced.rank_range (h : Sliced V K p) (hv : EACOMA.Admissible V)
    (c : RankRange V b) : Flag.Chain K p.1 p.2 b ⊥ ⊤ := by
  have hd := h.full
  rw [Flag.qDim,Flag.integral_top] at hd
  rcases c with hn|⟨hn,P,hp,h0,h1⟩|hb
  · exact Flag.chain_between (Flag.critical_bot _ _ _) (Flag.critical_top hd) bot_le
      (by rw [Flag.rank_bot,Flag.rank_top,zero_add,Fintype.card_fin]; exact hn)
  · have hc := Flag.qCritical_iff.mp ((h.critical hv).mp hp)
    have hleft := Flag.chain_between (b := b) (Flag.critical_bot _ _ _) hc bot_le
      (by rw [Flag.rank_bot,Flag.rank_integral]; omega)
    exact hleft.trans (Flag.chain_between hc (Flag.critical_top hd) le_top
      (by rw [Flag.rank_top,Flag.rank_integral,Fintype.card_fin]; omega))
  · have hc := Flag.qChain_iff.mp (h.bounded hv hb)
    rwa [Flag.integral_bot,Flag.integral_top] at hc

theorem strong_of_rank (sc : Rel.SC) (solve : Flag.RelativePointInput GoodSpace
    (fun k _ => k ≤ b)) (hn : 0 < n) (hv : EACOMA.Admissible V) (ha : a ∈ torus _)
    (c : RankRange V b) : Strong V a := by
  apply strong_of_sliced hn hv
  intro K hK hka q h
  obtain ⟨L,A,hKL,hL,hsc,_⟩ := extensions sc K hK
  obtain ⟨σ,hσ,hf,he,_⟩ := Flag.move_rows hKL hL h.free
  have hy (i : Fin n) : (σ ∘ q.2) i ≠ 0 :=
    (map_ne_zero_iff σ σ.injective).mpr (h.nonzero hv i)
  have hm (i : Fin n) : a i ∈ L := hKL (hka ⟨i,rfl⟩)
  have hr := (Flag.qRotund_iff.mp (h.rotund hv)).congr he
  have hc := ((h.rank_range hv c).congr he).div ha hm
  have hs := hc.solve_bounded (solve.strict (extensions sc)) hsc hL
    (fun i => div_ne_zero (hy i) (ha i)) (hf.div ha hm) (hr.div ha hm)
  obtain ⟨τ,hτ,hsol⟩ := Flag.translated_of_solved ha hm hs
  exact ⟨σ.trans τ,hσ.comp (hτ.small hKL),hsol⟩

/-- A block of rank one is necessarily dominant. -/
theorem zero_points : PointsUpTo 0 := by
  intro ι _ L A x y _ _ _ _ _ hf _ _ hn h
  rw [Nat.cast_zero] at h
  exact (not_lt_of_ge h (free_positive hf hn)).elim

theorem seac_rank_one (sc : Rel.SC) (hn : 0 < n)
    (hv : EACOMA.Admissible V) (ha : a ∈ torus _) (c : RankRange V 1) : Strong V a :=
  strong_of_rank sc (small_rank_points zero_points) hn hv ha c

end SEAC
