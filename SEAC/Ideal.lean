import SEAC.Dominant
import EACOMA

/-!
# A direct statement in the original order of the OMA variables

In the ideal presentation the left summand is additive. The geometric
library uses the opposite order in its polynomial evaluation. The
conversion below renames variables once and preserves coefficients.
-/

noncomputable section
set_option maxHeartbeats 1000000
namespace SEAC
open Geo EAC21 EACOMA MvPolynomial OMA.S_wpc_exponential_closedness

variable {n : ℕ} {I : Ideal (PolyRing n)} {a : Aff (Fin n)}

theorem rename_over {σ τ : Type} (f : σ → τ) {K : Base ℂ} (p : MvPolynomial σ ℂ)
    (hp : (p.coeffs : Set ℂ) ⊆ K) : ((rename f p).coeffs : Set ℂ) ⊆ K := by
  obtain ⟨q,rfl⟩ := descend hp
  have h : rename f (MvPolynomial.map (algebraMap K ℂ) q) ∈
      Set.range (MvPolynomial.map (algebraMap K ℂ) : MvPolynomial τ K → MvPolynomial τ ℂ) :=
    ⟨rename f q,map_rename _ _ _⟩
  intro c hc
  obtain ⟨t,rfl⟩ := mem_range_map_iff_coeffs_subset.mp h hc
  exact t.property

theorem ideal_generic {K : Base ℂ} (hi : I.IsPrime) (hy : CheckEAC.Y n ∉ I)
    {p : Ambient (Fin n)} (h : GenericAt (locus I) K p)
    (P : PolyRing n) (hp : (P.coeffs : Set ℂ) ⊆ K) :
    eval (pack n p) P = 0 ↔ P ∈ I := by
  let e := swapRows (Equiv.refl (Fin n))
  have he := h (rename e P) (rename_over e P hp)
  unfold e at he
  simp only [eval_swap] at he
  rw [CheckEAC.mem_iff I hi hy P, ← pack_locus]
  simpa only [Set.forall_mem_image] using he

/-- For arbitrary finite parameters, the full ideal gives the equations
at the point, and *all* relations over those parameters come from it. -/
theorem Strong.ideal (h : Strong (locus I) a) (hi : I.IsPrime) (hy : CheckEAC.Y n ∉ I)
    (T : Set ℂ) (ht : T.Finite) :
    ∃ z : Fin n → ℂ,
      (∀ P ∈ I, eval (Sum.elim z (expMap a z)) P = 0) ∧
      ∀ P : PolyRing n, (P.coeffs : Set ℂ) ⊆ IntermediateField.adjoin ℚ T →
        (eval (Sum.elim z (expMap a z)) P = 0 ↔ P ∈ I) := by
  obtain ⟨z,hz,hg,_⟩ := h.finite T ht
  change pack n (graph (expMap a) z) ∈ CheckEAC.points I at hz
  have hgen := ideal_generic (K := IntermediateField.adjoin ℚ T)
    (p := graph (expMap a) z) hi hy hg
  have he : pack n (graph (expMap a) z) = Sum.elim z (expMap a z) := rfl
  rw [he] at hz hgen
  exact ⟨z,hz.1,hgen⟩

/-- Dominant additive projection, in OMA notation, without translation. -/
theorem ideal_dominant (sc : Rel.SC) (hn : 0 < n) (hi : I.IsPrime) (hy : CheckEAC.Y n ∉ I)
    (ha : IsAdditivelyFree I) (hm : IsMultiplicativelyFree I) (hr : IsRotund I)
    (hp : additiveDimension (locus I) = n) (T : Set ℂ) (ht : T.Finite) :
    ∃ z : Fin n → ℂ,
      (∀ P ∈ I, eval (Sum.elim z (Complex.exp ∘ z)) P = 0) ∧
      ∀ P : PolyRing n, (P.coeffs : Set ℂ) ⊆ IntermediateField.adjoin ℚ T →
        (eval (Sum.elim z (Complex.exp ∘ z)) P = 0 ↔ P ∈ I) := by
  have h := seac_dominant sc hn (admissible_of_ideal hi hy ha hm hr)
    (a := 1) (fun _ => one_ne_zero) hp
  have he (z : Fin n → ℂ) : expMap 1 z = Complex.exp ∘ z := by
    funext i
    exact one_mul _
  simpa only [he] using h.ideal hi hy T ht

end SEAC
