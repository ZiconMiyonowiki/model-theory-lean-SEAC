import SEAC.FiniteRankReal

/-!
# Finite rational rank points on a free strict locus

Article 102, §1. The published single-equation inputs are explicit
proposition arguments. All changes of coordinates, joint support and
period estimates, removal of levels, and counting are derived here.
-/

noncomputable section
namespace SEAC.FiniteRank
open Geo MvPolynomial

variable {ι : Type} [Fintype ι] [Nonempty ι] {K : Flag.Base}
  {x y : ι → ℂ} {A : Submodule ℚ ℂ}

/-- A fixed K-principal open. The field test is needed for excluding
finitely many character levels in the dependent branch only. -/
theorem cover_field (g : Gunaydin) (l₁ : LaurentI) (l₂ : LaurentII)
    (hK : Flag.FiniteBase K) (hA : GoodSpace A) (hy : ∀ i, y i ≠ 0)
    (hf : Flag.Free K x y) (hs : Flag.Strict K x y)
    (hd : Flag.dim K x y ⊤ = Fintype.card ι) :
    ∃ (P : Eqn K ι) (T : ℕ → Finset (ι → ℂ)), aeval (Sum.elim x y) P ≠ 0 ∧
      Polylog (fun n => (T n).card) ∧ ∀ (n : ℕ) z, Candidate x y P z →
        (∀ i, z i ∈ A) → (∀ i, Complex.exp (z i) ∈ K) → ‖z‖ ≤ (n : ℝ) → z ∈ T n := by
  by_cases hi : AlgebraicIndependent K y
  · obtain ⟨P,T,hP,hT,h⟩ := dominant g l₂ hK hA hy hf hs hd hi
    exact ⟨P,T,hP,hT,fun n z hz ha _ => h n z hz ha⟩
  · obtain ⟨P,hP,h⟩ := dependent g l₁ hA hy hf hi
    exact ⟨P,fun _ => ∅,hP,⟨0,0,fun _ => by simp⟩,fun _ z hz ha hk _ => (h z hz ha hk).elim⟩

/-- The subpolynomial list interface for relative bases. The containment
of exponentials is the first conjunct of the relative input. No Schanuel
inequality, closure of K or choice of a radius-dependent open is used. -/
theorem cover (g : Gunaydin) (l₁ : LaurentI) (l₂ : LaurentII)
    (hK : Flag.FiniteBase K) (hA : GoodSpace A) (he : ∀ u ∈ A, Complex.exp u ∈ K)
    (hy : ∀ i, y i ≠ 0) (hf : Flag.Free K x y) (hs : Flag.Strict K x y)
    (hd : Flag.dim K x y ⊤ = Fintype.card ι) :
    ∃ (P : Eqn K ι) (T : ℕ → Finset (ι → ℂ)), aeval (Sum.elim x y) P ≠ 0 ∧
      Slow (fun n => (T n).card) ∧ ∀ (n : ℕ) z, Candidate x y P z →
        (∀ i, z i ∈ A) → ‖z‖ ≤ (n : ℝ) → z ∈ T n := by
  obtain ⟨P,T,hP,hT,h⟩ := cover_field g l₁ l₂ hK hA hy hf hs hd
  exact ⟨P,T,hP,hT.slow,fun n z hz ha => h n z hz ha (fun i => he _ (ha i))⟩

/-- Two external inputs suffice. The constant-coefficient coset statement
is a theorem here under the logarithmic input. -/
theorem cover_from_log (g : Gunaydin) (l : LaurentII)
    (hK : Flag.FiniteBase K) (hA : GoodSpace A) (he : ∀ u ∈ A, Complex.exp u ∈ K)
    (hy : ∀ i, y i ≠ 0) (hf : Flag.Free K x y) (hs : Flag.Strict K x y)
    (hd : Flag.dim K x y ⊤ = Fintype.card ι) :
    ∃ (P : Eqn K ι) (T : ℕ → Finset (ι → ℂ)), aeval (Sum.elim x y) P ≠ 0 ∧
      Slow (fun n => (T n).card) ∧ ∀ (n : ℕ) z, Candidate x y P z →
        (∀ i, z i ∈ A) → ‖z‖ ≤ (n : ℝ) → z ∈ T n :=
  cover g (laurentI_of_II l) l hK hA he hy hf hs hd

end SEAC.FiniteRank
