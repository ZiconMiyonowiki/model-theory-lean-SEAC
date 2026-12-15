import SEAC.FlagGeneric
import SEAC.FlagEnlarge
import SEAC.FlagBounds

/-!
# Pointwise formulation of the free strict input

Only forward polynomial implications and the expected transcendence
degree are required, with no automorphism in the pointwise hypothesis.
-/

noncomputable section
namespace SEAC.Flag
open Set Cardinal
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ]


variable {K L : Base} {A : Submodule ℚ ℂ} {X Y x y a : ι → ℂ}
variable {eligible : ℕ → Cardinal → Prop}

def Satisfies (K : Base) (X Y x y : ι → ℂ) : Prop :=
  ∀ P : MvPolynomial (ι ⊕ ι) K, MvPolynomial.aeval (Sum.elim X Y) P = 0 →
    MvPolynomial.aeval (Sum.elim x y) P = 0

def StrictPointInput (eligible : ℕ → Cardinal → Prop) : Prop :=
  ∀ {ι : Type} [Fintype ι] (K : Base) (X Y : ι → ℂ), FiniteBase K →
    (∀ i, Y i ≠ 0) → Free K X Y → Strict K X Y →
    dim K X Y ⊤ = Fintype.card ι → 0 < Fintype.card ι →
    eligible (Fintype.card ι) (adim K X) →
    ∃ z : ι → ℂ, Satisfies K X Y z (Complex.exp ∘ z) ∧
      td K (range z ∪ range (Complex.exp ∘ z)) = Fintype.card ι

omit [Fintype ι] in
theorem Satisfies.iff_ker : Satisfies K X Y x y ↔
    RingHom.ker (MvPolynomial.aeval (R := K) (Sum.elim X Y)) ≤
      RingHom.ker (MvPolynomial.aeval (R := K) (Sum.elim x y)) :=
  Iff.rfl

omit [Fintype ι] in
theorem Fixes.satisfies {σ : ℂ ≃+* ℂ} (h : Fixes σ K) (X Y : ι → ℂ) :
    Satisfies K X Y (σ ∘ X) (σ ∘ Y) := by
  apply Satisfies.iff_ker.mpr
  have he : σ ∘ Sum.elim X Y = Sum.elim (σ ∘ X) (σ ∘ Y) := by
    funext i
    cases i <;> rfl
  rw [← he]
  exact (h.sameKernel _).le

theorem Satisfies.orbit (h : Satisfies K X Y x y) (hK : FiniteBase K)
    (hd : td K (range x ∪ range y) = dim K X Y ⊤) :
    ∃ σ : ℂ ≃+* ℂ, Fixes σ K ∧ σ ∘ X = x ∧ σ ∘ Y = y := by
  obtain ⟨σ,hσ,he⟩ := orbit_of_generic hK (Satisfies.iff_ker.mp h)
    (by rw [range_sum,range_sum,hd,dim_top])
  exact ⟨σ,hσ,funext fun i => congrFun he (.inl i),funext fun i => congrFun he (.inr i)⟩

theorem strictPoint_iff : StrictPointInput eligible ↔ StrictInput eligible := by
  constructor
  · intro solve ι inst K X Y hK hy hf hs hd hn hc
    obtain ⟨z,hz,he⟩ := solve K X Y hK hy hf hs hd hn hc
    obtain ⟨σ,hσ,hx,hy'⟩ := hz.orbit hK (he.trans hd.symm)
    rw [← hx] at hy'
    exact ⟨σ,hσ,fun i => congrFun hy' i⟩
  · intro solve ι inst K X Y hK hy hf hs hd hn hc
    obtain ⟨z,⟨σ,hσ,hx,hy'⟩,he⟩ := (solve K X Y hK hy hf hs hd hn hc).generic
    exact ⟨z,by rw [← hy',← hx]; exact hσ.satisfies _ _,he.trans hd⟩

theorem Translated.point (h : Translated K X Y a) :
    ∃ z : ι → ℂ, Satisfies K X Y z (a * (Complex.exp ∘ z)) ∧
      td K (range z ∪ range (a * (Complex.exp ∘ z))) = dim K X Y ⊤ := by
  obtain ⟨z,⟨σ,hσ,hx,hy'⟩,he⟩ := h.generic
  exact ⟨z,by rw [← hy',← hx]; exact hσ.satisfies _ _,he⟩

theorem pointReduction (low : StrictPointInput (fun _ p => p ≤ 2))
    (full : StrictPointInput (fun n p => p = n))
    (four : StrictPointInput (fun n p => n = 4 ∧ p = 3))
    (sc : RelativeSC L A) (hKL : K ≤ L) (hL : FiniteBase L) (ha : ∀ i, a i ≠ 0)
    (hka : ∀ i, a i ∈ K) (hy : ∀ i, Y i ≠ 0) (hf : Free K X Y) (hr : QRotund K X Y)
    (hd : qDim K X Y ⊤ = Fintype.card ι) (hc : QCases K X Y) :
    ∃ z : ι → ℂ, Satisfies K X Y z (a * (Complex.exp ∘ z)) ∧
      td K (range z ∪ range (a * (Complex.exp ∘ z))) = Fintype.card ι := by
  rw [strictPoint_iff] at low full four
  have solve : StrictInput BasicCases := strictInputs low full four
  obtain ⟨z,hz,he⟩ := (reduceTranslated_rational solve sc hKL hL ha hka hy hf hr hd hc).point
  rw [qDim,integral_top] at hd
  exact ⟨z,hz,he.trans hd⟩

end SEAC.Flag
