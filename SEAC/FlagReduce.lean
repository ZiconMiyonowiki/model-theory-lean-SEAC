import SEAC.FlagChain
import SEAC.FlagStep

/-!
# Strict-to-general reduction at equal dimension
-/

noncomputable section
namespace SEAC.Flag
open Set Cardinal
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ]

variable {K : Base} {A : Submodule ℚ ℂ} {X Y : ι → ℂ}
variable {U V : Lattice ι} {b : ℕ}

theorem Chain.run (hc : Chain K X Y b U V) (h : Witness K X Y U)
    (solve : StrictInput BasicCases) (sc : RelativeSC K A) (hK : FiniteBase K)
    (hy : ∀ i, Y i ≠ 0) (hf : Free K X Y) (hr : Rotund K X Y)
    (ok : b ≤ 4 ∨ adim K X ≤ 2 ∨ adim K X = Fintype.card ι) :
    Witness K X Y V := by
  induction hc with
  | refl => exact h
  | step _ ha hb ih =>
    apply ih.advance ha solve sc hK hy hf hr
    rcases ok with h'|h'
    · exact .inl (hb.trans (by omega))
    · exact .inr h'

theorem ShortFlag.solve (hc : ShortFlag K X Y)
    (solve : StrictInput BasicCases) (sc : RelativeSC K A) (hK : FiniteBase K)
    (hy : ∀ i, Y i ≠ 0) (hf : Free K X Y) (hr : Rotund K X Y) :
    Solved K X Y :=
  (Chain.run hc (witness_bot _ _ _) solve sc hK hy hf hr (.inl le_rfl)).finish

theorem reduce (solve : StrictInput BasicCases) (sc : RelativeSC K A) (hK : FiniteBase K)
    (hy : ∀ i, Y i ≠ 0) (hf : Free K X Y) (hr : Rotund K X Y)
    (hd : dim K X Y ⊤ = Fintype.card ι) (hc : Cases K X Y) : Solved K X Y := by
  rcases hc with hn|⟨hn,hp⟩|hs|hp
  · exact (short_of_small hd hn).solve solve sc hK hy hf hr
  · exact (short_of_critical hd hn.le hp).solve solve sc hK hy hf hr
  · exact hs.solve solve sc hK hy hf hr
  · exact ((chain_full hd).run (witness_bot _ _ _) solve sc hK hy hf hr (.inr hp)).finish

theorem Solved.generic (h : Solved K X Y) :
    ∃ z : ι → ℂ, (∃ σ : ℂ ≃+* ℂ, Fixes σ K ∧ σ ∘ X = z ∧ σ ∘ Y = Complex.exp ∘ z) ∧
      td K (range z ∪ range (Complex.exp ∘ z)) = dim K X Y ⊤ := by
  obtain ⟨σ,hσ,he⟩ := h
  have h' : σ ∘ Y = Complex.exp ∘ (σ ∘ X) := funext he
  exact ⟨_,⟨σ,hσ,rfl,h'⟩,by rw [← h',← dim_top,hσ.dim_image]⟩

end SEAC.Flag
