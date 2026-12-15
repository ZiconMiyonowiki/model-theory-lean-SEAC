import SEAC.AxSolution
import SEAC.AxGeometric

/-!
# A uniform principal open in a free, strict, equidimensional locus

The polynomial depends only on the locus over K. It is valid
simultaneously for every relative Schanuel space over this field.

The geometric statement for arbitrary integral matrices and arbitrary
points of sufficiently high degree is `uniform_matrices`.
-/

noncomputable section
namespace SEAC.Ax
open Set Cardinal SEAC.Flag MvPolynomial
open scoped Classical

variable {ι : Type} [Fintype ι] {K : Base} [IsAlgClosed K] {X Y : ι → ℂ}

theorem uniform_all
    (hy : ∀ i, Y i ≠ 0) (hf : Free K X Y)
    (hs : Strict K X Y) (hd : dim K X Y ⊤ = Fintype.card ι) :
    ∃ p : MvPolynomial (ι ⊕ ι) K, aeval (Sum.elim X Y) p ≠ 0 ∧
    ∀ z : ι → ℂ, Satisfies K X Y z (Complex.exp ∘ z) →
      aeval (Sum.elim z (Complex.exp ∘ z)) p ≠ 0 →
    ∀ A : Submodule ℚ ℂ, RelativeSC K A →
      (LinearIndependent ℚ (A.mkQ ∘ z) ∧
        td K (range z ∪ range (Complex.exp ∘ z)) = Fintype.card ι) ∨
      ((¬ LinearIndependent ℚ (A.mkQ ∘ z)) ∧ (∀ i, Complex.exp (z i) ∈ K) ∧
        ∀ v : ι → ℂ, (∀ m : Row ι, rowAdd z m ∈ A → rowAdd v m = 0) →
          Satisfies K X Y (z + v) (Complex.exp ∘ z)) := by
  obtain ⟨p,hp,h⟩ := uniform_frame hy hf hs hd
  refine ⟨p,hp,fun z hz hq A sc => ?_⟩
  by_cases hi : LinearIndependent ℚ (A.mkQ ∘ z)
  · exact .inl ⟨hi,generic sc hd hz hi⟩
  · have hc := h z _ hz (fun i => Complex.exp_ne_zero _) hq (find_frame sc hi)
    exact .inr ⟨hi,hc,affine sc hz hc⟩

theorem generic_of_nonconstant
    (hy : ∀ i, Y i ≠ 0) (hf : Free K X Y)
    (hs : Strict K X Y) (hd : dim K X Y ⊤ = Fintype.card ι) :
    ∃ p : MvPolynomial (ι ⊕ ι) K, aeval (Sum.elim X Y) p ≠ 0 ∧
      ∀ z : ι → ℂ, Satisfies K X Y z (Complex.exp ∘ z) →
        aeval (Sum.elim z (Complex.exp ∘ z)) p ≠ 0 →
        (∃ i, Complex.exp (z i) ∉ K) →
        ∀ A : Submodule ℚ ℂ, RelativeSC K A →
          LinearIndependent ℚ (A.mkQ ∘ z) ∧
          td K (range z ∪ range (Complex.exp ∘ z)) = Fintype.card ι := by
  obtain ⟨p,hp,h⟩ := uniform_all hy hf hs hd
  refine ⟨p,hp,fun z hz hq hn A sc => ?_⟩
  obtain ⟨i,hi⟩ := hn
  exact (h z hz hq A sc).resolve_right fun hb => hi (hb.2.1 i)

end SEAC.Ax
