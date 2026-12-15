import SEAC.RelEquivalent
import SEAC.RelExtraction
import SEAC.RelRelations
import SEAC.RelPartial

/-!
# Schanuel over finite parameter fields and independent algebraic logarithms

The input `SC` is exactly the rationally independent tuple inequality.
Both applications below are theorems parameterized by that input.
-/

noncomputable section
namespace SEAC.Rel
open Set Module Cardinal
open scoped Classical

/-- Choose A and K before any index set, tuple or translation. The
stronger rank estimate over K and the full estimate over the original
field hold for the same choice of A. -/
theorem relative_schanuel (sc : SC) (F : IntermediateField ℚ ℂ) [FinTrdeg ℚ F]
    {S : Set ℂ} (hS : S.Finite) :
    ∃ A : Submodule ℚ ℂ, FiniteDimensional ℚ A ∧ S ⊆ A ∧ tau ∈ A ∧ F ≤ K A ∧
      IsAlgClosed (K A) ∧ FinTrdeg ℚ (K A) ∧
      (∀ x ∈ A, x ∈ K A ∧ Complex.exp x ∈ K A) ∧
      (∀ (ι : Type) [Finite ι] (z : ι → ℂ),
        (finrank ℚ (Submodule.span ℚ (range (A.mkQ ∘ z))) : Cardinal) ≤
          Algebra.trdeg (K A)
            (IntermediateField.adjoin (K A) (range z ∪ range (Complex.exp ∘ z)))) ∧
      (∀ (ι : Type) [Fintype ι] (z a : ι → ℂ), (∀ i, a i ∈ F) → (∀ i, a i ≠ 0) →
        (∀ m : ι → ℤ, (∑ i, m i • z i) ∈ A → m = 0) →
        (Fintype.card ι : Cardinal) ≤ Algebra.trdeg F
          (IntermediateField.adjoin F (range z ∪ range (fun i => a i * Complex.exp (z i))))) := by
  obtain ⟨A,b,hF⟩ := exists_base_over sc F hS
  exact ⟨A,b.finite,b.contains,b.mem_tau,hF,K_isAlgClosed A,b.finite_K,
    fun _ hx => mem_K hx, by intro ι _ z; exact b.rank z,
    by intro ι _ z a; exact b.full_rows hF z a⟩

/-- For the same A, choose a basis of the algebraic logarithms containing
the period, extend it to a basis of A and prescribe arbitrary
derivatives on the first group inside any field containing it. -/
theorem relative_with_logs (sc : SC) (F : IntermediateField ℚ ℂ) [FinTrdeg ℚ F]
    {S : Set ℂ} (hS : S.Finite) :
    ∃ (A : Submodule ℚ ℂ) (T U : Set ℂ), Base A S ∧ F ≤ K A ∧ Adapted A T U ∧
      T.Finite ∧ U.Finite ∧ AlgebraicIndependent ℚ (Subtype.val : T → ℂ) ∧
      ∀ (L : IntermediateField ℚ ℂ) (hL : T ⊆ L) (d : T → L),
        ∃ D : Derivation ℚ L L, ∀ i : T, D ⟨i.val,hL i.property⟩ = d i := by
  obtain ⟨A,b,hF⟩ := exists_base_over sc F hS
  obtain ⟨T,U,h⟩ := exists_adapted b.mem_tau
  have := b.finite
  exact ⟨A,T,U,b,hF,h,h.finite.1,h.finite.2,h.independent sc,h.derivation sc⟩

end SEAC.Rel
