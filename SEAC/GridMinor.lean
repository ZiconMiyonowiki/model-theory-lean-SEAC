import SEAC.GridRank

/-!
# Rank of the evaluation matrix near an integer grid

All minors here have the same format, even for arbitrarily many rows.
The estimates therefore depend only on the list of monomials.
-/

noncomputable section
namespace SEAC.Grid
open MvPolynomial Matrix

variable {ι δ σ : Type} [Fintype ι] [Fintype δ]

def evaluate (e : δ → ι →₀ ℕ) (x : σ → ι → ℂ) : Matrix σ δ ℂ :=
  Matrix.of fun a j => ∏ i, (x a i) ^ (e j i)

def Dependent (e : δ → ι →₀ ℕ) (x : σ → ι → ℂ) : Prop :=
  ∃ v : δ → ℂ, v ≠ 0 ∧ (evaluate e x).mulVec v = 0

variable [DecidableEq δ]

def minor (e : δ → ι →₀ ℕ) : MvPolynomial (δ × ι) ℤ :=
  (Matrix.of fun r j => ∏ i, X (r,i) ^ (e j i) : Matrix δ δ (MvPolynomial (δ × ι) ℤ)).det

theorem aeval_minor (e : δ → ι →₀ ℕ) (x : σ → ι → ℂ) (r : δ → σ) :
    aeval (fun p : δ × ι => x (r p.1) p.2) (minor e) =
      ((evaluate e x).submatrix r id).det := by
  rw [minor,AlgHom.map_det]
  congr 1
  ext i j
  change aeval _ (∏ k, X (i,k) ^ (e j k)) = ∏ k, x (r i) k ^ (e j k)
  rw [map_prod]
  exact Finset.prod_congr rfl fun k _ => by rw [map_pow,aeval_X]

theorem rank_transfer (e : δ → ι →₀ ℕ) :
    ∃ (B : ℝ) (d : ℕ), 0 ≤ B ∧ ∀ R ε : ℝ, 1 ≤ R → 0 ≤ ε → B * R^d * ε < 1 →
      ∀ {σ : Type} [Finite σ] (x : σ → ι → ℤ) (z : σ → ι → ℂ),
      (∀ a i, ‖(x a i : ℂ)‖ ≤ R) → (∀ a i, ‖z a i‖ ≤ R) →
      (∀ a i, ‖(x a i : ℂ) - z a i‖ ≤ ε) →
      Dependent e z → Dependent e (fun a i => (x a i : ℂ)) := by
  obtain ⟨B,d,hb,h⟩ := transfer (minor e)
  refine ⟨B,d,hb,?_⟩
  intro R ε hr he hl σ _ x z hx hz hd hv
  apply singular
  intro r
  rw [← aeval_minor]
  refine h R ε hr he hl (fun p => x (r p.1) p.2) (fun p => z (r p.1) p.2)
    (fun _ => hx _ _) (fun _ => hz _ _) (fun _ => hd _ _) ?_
  rw [aeval_minor]
  exact (singular_iff (evaluate e z)).mp hv r

end SEAC.Grid
