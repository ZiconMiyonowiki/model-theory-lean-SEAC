import SEAC.FlagClosed
import SEAC.FlagPoint

/-!
# Only free strict points over closed relative bases are needed

P can, for example, require that A have finite rational dimension and
contain a prescribed period. No property of P is used in this reduction.
-/

noncomputable section
namespace SEAC.Flag
open Set Cardinal
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ]

variable {K L : Base} {A : Submodule ℚ ℂ} {X Y X' Y' a : ι → ℂ}
variable {eligible : ℕ → Cardinal → Prop} {P : Submodule ℚ ℂ → Prop}

def RelativeExtensions (P : Submodule ℚ ℂ → Prop) : Prop :=
  ∀ K : Base, FiniteBase K → ∃ (L : Base) (A : Submodule ℚ ℂ),
    K ≤ L ∧ FiniteBase L ∧ RelativeSC L A ∧ P A

def RelativePointInput (P : Submodule ℚ ℂ → Prop) (eligible : ℕ → Cardinal → Prop) : Prop :=
  ∀ {ι : Type} [Fintype ι] (K : Base) (A : Submodule ℚ ℂ) (X Y : ι → ℂ),
    FiniteBase K → IsAlgClosed K → RelativeSC K A → P A →
    (∀ i, Y i ≠ 0) → Free K X Y → Strict K X Y →
    dim K X Y ⊤ = Fintype.card ι → 0 < Fintype.card ι →
    eligible (Fintype.card ι) (adim K X) →
    ∃ z : ι → ℂ, Satisfies K X Y z (Complex.exp ∘ z) ∧
      td K (range z ∪ range (Complex.exp ∘ z)) = Fintype.card ι

theorem Strict.congr (hs : Strict K X Y) (he : ∀ U, dim L X' Y' U = dim K X Y U) :
    Strict L X' Y' := by
  unfold Strict ProperCritical Critical Rotund
  simp_rw [he]
  exact hs

theorem RelativeExtensions.closed (ext : RelativeExtensions P) (hK : FiniteBase K) :
    ∃ (L : Base) (A : Submodule ℚ ℂ), K ≤ L ∧ FiniteBase L ∧ IsAlgClosed L ∧
      RelativeSC L A ∧ P A := by
  obtain ⟨L,A,hKL,hL,sc,hp⟩ := ext K hK
  exact ⟨close L,A,hKL.trans (le_close _),hL.close,close_isAlgClosed _,sc.close,hp⟩

theorem RelativePointInput.strict (solve : RelativePointInput P eligible)
    (ext : RelativeExtensions P) : StrictInput eligible := by
  intro ι inst K X Y hK hy hf hs hd hn hc
  obtain ⟨L,A,hKL,hL,hclosed,sc,hp⟩ := ext.closed hK
  obtain ⟨σ,hσ,hf',he,ha⟩ := move_rows hKL hL hf
  have hy' (i : ι) : (σ ∘ Y) i ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr (hy i)
  have hd' := (he ⊤).trans hd
  obtain ⟨z,hz,ht⟩ := solve L A _ _ hL hclosed sc hp hy' hf' (hs.congr he) hd' hn
    (by rw [ha]; exact hc)
  obtain ⟨τ,hτ,hx,hy''⟩ := hz.orbit hL (ht.trans hd'.symm)
  rw [← hx] at hy''
  exact ⟨σ.trans τ,hσ.comp (hτ.small hKL),fun i => congrFun hy'' i⟩

theorem relativeReduction (ext : RelativeExtensions P)
    (low : RelativePointInput P (fun _ p => p ≤ 2))
    (full : RelativePointInput P (fun n p => p = n))
    (four : RelativePointInput P (fun n p => n = 4 ∧ p = 3))
    (hK : FiniteBase K) (ha : ∀ i, a i ≠ 0) (hka : ∀ i, a i ∈ K)
    (hy : ∀ i, Y i ≠ 0) (hf : Free K X Y) (hr : QRotund K X Y)
    (hd : qDim K X Y ⊤ = Fintype.card ι) (hc : QCases K X Y) :
    Translated K X Y a := by
  obtain ⟨L,A,hKL,hL,sc,_⟩ := ext K hK
  have solve : StrictInput BasicCases :=
    strictInputs (low.strict ext) (full.strict ext) (four.strict ext)
  exact reduceTranslated_rational solve sc hKL hL ha hka hy hf hr hd hc

end SEAC.Flag
