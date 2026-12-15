import SEAC.Ideal
import SEAC.Curves

/-! # The additive curve theorem in the OMA variable order -/

noncomputable section
set_option maxHeartbeats 1000000
namespace SEAC
open Geo EAC21 EACOMA MvPolynomial OMA.S_wpc_exponential_closedness FiniteRank

variable {n : ℕ} {I : Ideal (PolyRing n)}

/-- Additive curve, in OMA notation, with arbitrary finite parameters. -/
theorem ideal_curve (sc : Rel.SC) (g : Gunaydin) (l : LaurentII)
    (hn : 0 < n) (hi : I.IsPrime) (hy : CheckEAC.Y n ∉ I)
    (ha : IsAdditivelyFree I) (hm : IsMultiplicativelyFree I) (hr : IsRotund I)
    (hp : additiveDimension (locus I) = 1) (T : Set ℂ) (ht : T.Finite) :
    ∃ z : Fin n → ℂ,
      (∀ P ∈ I, eval (Sum.elim z (Complex.exp ∘ z)) P = 0) ∧
      ∀ P : PolyRing n, (P.coeffs : Set ℂ) ⊆ IntermediateField.adjoin ℚ T →
        (eval (Sum.elim z (Complex.exp ∘ z)) P = 0 ↔ P ∈ I) := by
  have h := seac_curve sc g l hn (admissible_of_ideal hi hy ha hm hr)
    (a := 1) (fun _ => one_ne_zero) hp.le
  have he (z : Fin n → ℂ) : expMap 1 z = Complex.exp ∘ z := by
    funext i
    exact one_mul _
  simpa only [he] using h.ideal hi hy T ht

end SEAC
