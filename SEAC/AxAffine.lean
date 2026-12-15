import SEAC.AxIndependence
import SEAC.FlagPoint
import Mathlib.Algebra.MvPolynomial.Monad

/-!
# The full affine slice at a point with multiplicative part in K
-/

noncomputable section
namespace SEAC.Ax
open Set EAC21.Arc SEAC.Flag MvPolynomial
open scoped Classical

variable {ι κ : Type} {K : Base} {A : Submodule ℚ ℂ} {X Y z v y : ι → ℂ}

theorem polynomial_family {w : κ → ℂ} (hi : AlgebraicIndependent K w)
    (p : ι → MvPolynomial κ K) (hy : ∀ i, y i ∈ K)
    (hz : Satisfies K X Y (fun i => aeval w (p i)) y) (w' : κ → ℂ) :
    Satisfies K X Y (fun i => aeval w' (p i)) y := by
  let q := Sum.elim p (fun i => C (⟨y i,hy i⟩ : K) : ι → MvPolynomial κ K)
  intro r hr
  have h (x : κ → ℂ) :
      aeval x (bind₁ q r) = aeval (Sum.elim (fun i => aeval x (p i)) y) r := by
    rw [aeval_bind₁]
    apply congrArg (fun u : ι ⊕ ι → ℂ => aeval u r)
    funext i
    cases i with
    | inl j => rfl
    | inr j => exact aeval_C x (⟨y j,hy j⟩ : K)
  have h0 : bind₁ q r = 0 := (algebraicIndependent_iff.mp hi) _
    ((h w).trans (hz r hr))
  rw [← h,h0,map_zero]

def affinePoly (k : K) [Fintype κ] (c : κ → ℚ) : MvPolynomial κ K :=
  C k + ∑ j, C (c j : K) * MvPolynomial.X j

theorem eval_affinePoly (k : K) [Fintype κ] (c : κ → ℚ) (x : κ → ℂ) :
    aeval x (affinePoly k c) = k + ∑ j, c j • x j := by
  simp only [affinePoly,map_add,map_sum,map_mul,aeval_C,aeval_X,map_ratCast,Rat.smul_def]
  rfl

variable [Fintype ι]

omit [Fintype ι] in
theorem affine_from_coordinates {s : Finset ι}
    (hz : Satisfies K X Y z y) (hy : ∀ i, y i ∈ K)
    (hi : AlgebraicIndependent K (fun j : s => z j)) (k : ι → K) (c : ι → s → ℚ)
    (hz' : ∀ i, z i = k i + ∑ j : s, c i j • z j)
    (hv' : ∀ i, v i = ∑ j : s, c i j • v j) : Satisfies K X Y (z + v) y := by
  let p (i : ι) := affinePoly (k i) (c i)
  have he : (fun i => aeval (fun j : s => z j) (p i)) = z :=
    funext fun i => (eval_affinePoly _ _ _).trans (hz' i).symm
  have he' : (fun i => aeval (fun j : s => z j + v j) (p i)) = z + v := by
    funext i
    rw [show p i = affinePoly (k i) (c i) from rfl,eval_affinePoly,Pi.add_apply]
    simp only [smul_add,Finset.sum_add_distrib,← add_assoc,← hz',← hv']
  rw [← he']
  exact polynomial_family hi p hy (by rw [he]; exact hz) _

theorem affine (sc : RelativeSC K A)
    (hz : Satisfies K X Y z (Complex.exp ∘ z)) (hy : ∀ i, Complex.exp (z i) ∈ K)
    (v : ι → ℂ) (hv : ∀ m : Row ι, rowAdd z m ∈ A → rowAdd v m = 0) :
    Satisfies K X Y (z + v) (Complex.exp ∘ z) := by
  obtain ⟨s,hi,hm,_⟩ := span_columns (K := ℚ) (A.mkQ ∘ z)
  have hi' := independent_projection sc s hi hy
  obtain ⟨k,c,hz',hv'⟩ := affine_coordinates sc hm
  exact affine_from_coordinates hz hy hi' k c hz' (hv' v hv)

end SEAC.Ax
