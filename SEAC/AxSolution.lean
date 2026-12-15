import SEAC.AxUniform
import SEAC.AxAffine

/-!
# The generic branch and the uniform affine branch
-/

noncomputable section
namespace SEAC.Ax
open Set Cardinal SEAC.Flag MvPolynomial
open scoped Classical

variable {ι : Type} [Fintype ι] {K : Base} {A : Submodule ℚ ℂ} {X Y z : ι → ℂ}

theorem td_of_kernel_le {x y : ι → ℂ}
    (h : RingHom.ker (aeval (R := K) x) ≤ RingHom.ker (aeval (R := K) y)) :
    td K (range y) ≤ td K (range x) := by
  obtain ⟨d,hx,hx'⟩ := SEAC.tuple_dimension K x
  obtain ⟨e,hy,hy'⟩ := SEAC.tuple_dimension K y
  have hp := RingHom.ker_isPrime (aeval (R := K) x)
  have hq := RingHom.ker_isPrime (aeval (R := K) y)
  let P := (⟨RingHom.ker (aeval (R := K) x),RingHom.ker_isPrime _⟩ :
    PrimeSpectrum (MvPolynomial ι K))
  let Q := (⟨RingHom.ker (aeval (R := K) y),RingHom.ker_isPrime _⟩ :
    PrimeSpectrum (MvPolynomial ι K))
  have he : Order.coheight Q ≤ Order.coheight P := Order.coheight_anti (show P ≤ Q from h)
  have h₁ : Order.coheight P = d := quotient_coheight _ hx
  have h₂ : Order.coheight Q = e := quotient_coheight _ hy
  rw [h₁,h₂] at he
  have hl : e ≤ d := by exact_mod_cast he
  exact hy'.le.trans ((Nat.cast_le.mpr hl).trans hx'.ge)

theorem generic (sc : RelativeSC K A) (hd : dim K X Y ⊤ = Fintype.card ι)
    (hz : Satisfies K X Y z (Complex.exp ∘ z)) (hi : LinearIndependent ℚ (A.mkQ ∘ z)) :
    td K (range z ∪ range (Complex.exp ∘ z)) = Fintype.card ι := by
  have h := td_of_kernel_le (Satisfies.iff_ker.mp hz)
  rw [range_sum,range_sum,← dim_top K X Y,hd] at h
  exact le_antisymm h (sc.2 z hi)

theorem solved (sc : RelativeSC K A) (hK : FiniteBase K)
    (hd : dim K X Y ⊤ = Fintype.card ι)
    (hz : Satisfies K X Y z (Complex.exp ∘ z)) (hi : LinearIndependent ℚ (A.mkQ ∘ z)) :
    Solved K X Y := by
  obtain ⟨σ,hσ,hx,hy⟩ := hz.orbit hK ((generic sc hd hz hi).trans hd.symm)
  rw [← hx] at hy
  exact ⟨σ,hσ,fun i => congrFun hy i⟩

variable [IsAlgClosed K]

theorem uniform_affine (sc : RelativeSC K A)
    (hy : ∀ i, Y i ≠ 0) (hf : Free K X Y)
    (hs : Strict K X Y) (hd : dim K X Y ⊤ = Fintype.card ι) :
    ∃ p : MvPolynomial (ι ⊕ ι) K, aeval (Sum.elim X Y) p ≠ 0 ∧
      ∀ z : ι → ℂ, Satisfies K X Y z (Complex.exp ∘ z) →
        aeval (Sum.elim z (Complex.exp ∘ z)) p ≠ 0 →
        ¬ LinearIndependent ℚ (A.mkQ ∘ z) →
        (∀ i, Complex.exp (z i) ∈ K) ∧
        ∀ v : ι → ℂ, (∀ m : Row ι, rowAdd z m ∈ A → rowAdd v m = 0) →
          Satisfies K X Y (z + v) (Complex.exp ∘ z) := by
  obtain ⟨p,hp,h⟩ := uniform sc hy hf hs hd
  refine ⟨p,hp,fun z hz he hn => ?_⟩
  have hc := h z hz he hn
  exact ⟨hc,affine sc hz hc⟩

end SEAC.Ax
