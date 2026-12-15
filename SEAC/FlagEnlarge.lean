import SEAC.FlagMoveRows
import SEAC.FlagRationalChain
import SEAC.FlagTranslation

/-!
# Passing to an auxiliary field for the relative Schanuel hypothesis
-/

noncomputable section
namespace SEAC.Flag
open Set Cardinal
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ]


variable {K L : Base} {A : Submodule ℚ ℂ} {X Y X' Y' a : ι → ℂ}
variable {U V : Lattice ι} {b : ℕ}

theorem Rotund.congr (hr : Rotund K X Y) (he : ∀ U, dim L X' Y' U = dim K X Y U) :
    Rotund L X' Y' := by
  intro U hu
  rw [he]
  exact hr U hu

theorem Chain.congr (hc : Chain K X Y b U V) (he : ∀ U, dim L X' Y' U = dim K X Y U) :
    Chain L X' Y' b U V := by
  induction hc with
  | refl => exact .refl
  | step _ ha hb ih =>
    refine .step ih ?_ hb
    unfold Adjacent Critical
    simp_rw [he]
    exact ha

theorem Cases.congr (hc : Cases K X Y) (he : ∀ U, dim L X' Y' U = dim K X Y U)
    (ha : adim L X' = adim K X) : Cases L X' Y' := by
  unfold Cases ProperCritical Critical
  simp_rw [he,ha]
  exact hc.imp_right fun h => h.imp_right fun h' => h'.imp_left fun hs => Chain.congr hs he

theorem reduceTranslated_enlarged (solve : StrictInput BasicCases) (sc : RelativeSC L A)
    (hKL : K ≤ L) (hL : FiniteBase L) (ha : ∀ i, a i ≠ 0) (hka : ∀ i, a i ∈ K)
    (hy : ∀ i, Y i ≠ 0) (hf : Free K X Y) (hr : Rotund K X Y)
    (hd : dim K X Y ⊤ = Fintype.card ι) (hc : Cases K X Y) : Translated K X Y a := by
  obtain ⟨σ,hσ,hf',he,hp⟩ := move_rows hKL hL hf
  have hy' (i : ι) : (σ ∘ Y) i ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr (hy i)
  obtain ⟨τ,hτ,ht⟩ := reduceTranslated solve sc hL ha (fun i => hKL (hka i)) hy' hf'
    (hr.congr he) ((he ⊤).trans hd) (hc.congr he hp)
  exact ⟨σ.trans τ,hσ.comp (hτ.small hKL),ht⟩

theorem reduceTranslated_rational (solve : StrictInput BasicCases) (sc : RelativeSC L A)
    (hKL : K ≤ L) (hL : FiniteBase L) (ha : ∀ i, a i ≠ 0) (hka : ∀ i, a i ∈ K)
    (hy : ∀ i, Y i ≠ 0) (hf : Free K X Y) (hr : QRotund K X Y)
    (hd : qDim K X Y ⊤ = Fintype.card ι) (hc : QCases K X Y) : Translated K X Y a := by
  rw [qDim,integral_top] at hd
  exact reduceTranslated_enlarged solve sc hKL hL ha hka hy hf (qRotund_iff.mp hr) hd
    (qCases_iff.mp hc)

end SEAC.Flag
