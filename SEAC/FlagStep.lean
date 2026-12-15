import SEAC.FlagAdditive
import SEAC.FlagRankOne

/-!
# Adjoining one actual exponential block without changing a previous point
-/

noncomputable section
namespace SEAC.Flag
open Set Cardinal
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ]

variable {K : Base} {A : Submodule ℚ ℂ} {X Y : ι → ℂ} {U V : Lattice ι}
variable {f : Rows κ ι} {eligible : ℕ → Cardinal → Prop}

def Witness (K : Base) (X Y : ι → ℂ) (U : Lattice ι) : Prop :=
  ∃ σ : ℂ ≃+* ℂ, Fixes σ K ∧ Realized (σ ∘ X) (σ ∘ Y) U

theorem Witness.finish (h : Witness K X Y ⊤) : Solved K X Y := by
  obtain ⟨σ,hσ,he⟩ := h
  exact ⟨σ,hσ,he.point⟩

theorem witness_bot (K : Base) (X Y : ι → ℂ) : Witness K X Y ⊥ := by
  refine ⟨RingEquiv.refl ℂ,fun _ _ => rfl,?_⟩
  intro u hu
  rw [show u = 0 from hu,rowMul_zero,rowAdd_zero,Complex.exp_zero]

theorem Realized.glue (h : Realized X Y U) (hy : ∀ i, Y i ≠ 0) (s : Split U V f)
    (hs : Solved (enlarge K (values X Y U)) (projA f X) (projM f Y)) :
    Witness K X Y V := by
  obtain ⟨σ,hσ,he⟩ := hs
  have hy' (i : ι) : (σ ∘ Y) i ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr (hy i)
  refine ⟨σ,hσ.small (le_enlarge _ _),?_⟩
  rw [← s.join]
  apply (h.persist hσ).sup hy'
  apply realized_range f hy'
  rw [projA_apply,projM_apply]
  exact he

theorem Adjacent.advance (ha : Adjacent K X Y U V) (s : Split U V f)
    (solve : StrictInput eligible) (sc : RelativeSC K A) (hK : FiniteBase K)
    (hy : ∀ i, Y i ≠ 0) (hf : Free K X Y) (hr : Rotund K X Y) (h : Realized X Y U)
    (ok : eligible (Fintype.card κ) (adim (enlarge K (values X Y U)) (projA f X))) :
    Witness K X Y V := by
  apply h.glue hy s
  by_cases hb : Free (enlarge K (values X Y U)) (projA f X) (projM f Y)
  · have hE : FiniteBase (enlarge K (values X Y U)) := hK.enlarge (by
      change dim K X Y U < ℵ₀
      rw [ha.1.2]
      exact natCast_lt_aleph0)
    exact solve _ _ _ hE (projM_ne _ hy) hb (ha.residual_strict hr hy s)
      (ha.residual_top hy s) (ha.gap_pos s) ok
  · exact ha.solve_nonfree s sc hy hf hr h hb

theorem Witness.advance (h : Witness K X Y U) (ha : Adjacent K X Y U V)
    (solve : StrictInput BasicCases) (sc : RelativeSC K A) (hK : FiniteBase K)
    (hy : ∀ i, Y i ≠ 0) (hf : Free K X Y) (hr : Rotund K X Y)
    (ok : rank V ≤ rank U + 4 ∨ adim K X ≤ 2 ∨ adim K X = Fintype.card ι) :
    Witness K X Y V := by
  obtain ⟨σ,hσ,he⟩ := h
  obtain ⟨k,g,hg⟩ := ha.1.1.rows ha.2.2.1.le
  have hy' (i : ι) : (σ ∘ Y) i ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr (hy i)
  have hc : BasicCases (Fintype.card (Fin k))
      (adim (enlarge K (values (σ ∘ X) (σ ∘ Y) U)) (projA g (σ ∘ X))) := by
    rcases ok with h1|h2|h3
    · exact .inl (Nat.add_le_add_iff_left.mp (hg.rank_eq ▸ h1))
    · exact .inr (.inl (residual_small g ((hσ.adim_image X).trans_le h2) _))
    · exact .inr (.inr (residual_full ((hσ.adim_image X).trans h3) (ha.map hσ) hg))
  obtain ⟨τ,hτ,he'⟩ := (ha.map hσ).advance hg solve sc hK hy' (hf.map hσ) (hr.map hσ) he hc
  exact ⟨σ.trans τ,hσ.comp hτ,he'⟩

end SEAC.Flag
