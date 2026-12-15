import SEAC.FuncConstants
import SEAC.FuncHeight
import Mathlib.Algebra.MvPolynomial.Eval

/-! Fixed complex polynomial data with rational parameters. -/

open Polynomial
noncomputable section
namespace SEAC.Func

open Filter

variable {κ : Type}

abbrev Family (κ : Type) := Finset (Polynomial (MvPolynomial κ ℂ))

def specialize (q : κ → ℚ) (p : Polynomial (MvPolynomial κ ℂ)) : ℂ[X] :=
  p.map (MvPolynomial.eval (fun i => (q i : ℂ)))

def IsRootIn (P : Family κ) (q : κ → ℚ) (x : ℂ) : Prop :=
  ∃ p ∈ P, specialize q p ≠ 0 ∧ (specialize q p).eval x = 0

def HeightLE (q : κ → ℚ) (H : ℕ) : Prop :=
  ∀ j, (q j).num.natAbs ≤ H ∧ (q j).den ≤ H

/-- The coefficient set is fixed even when different members of a family
are used at different parameters or for different coordinates. -/
def coeffs (P : Family κ) : Finset ℂ := by
  classical
  exact P.biUnion (fun p => (Finset.range (p.natDegree + 1)).biUnion
    (fun i => (p.coeff i).support.image (p.coeff i).coeff))

lemma germ_mv_eval {K : Subfield HField} {p : MvPolynomial κ ℂ} {x : ℕ → κ → ℂ}
    (hp : ∀ a ∈ p.support, fixC (p.coeff a) ∈ K)
    (hx : ∀ j, germ (fun n => x n j) ∈ K) :
    germ (fun n => MvPolynomial.eval (x n) p) ∈ K := by
  have he : (fun n => MvPolynomial.eval (x n) p) =
      ∑ a ∈ p.support, (fun _ : ℕ => p.coeff a) *
        ∏ j ∈ a.support, (fun n => x n j) ^ a j := by
    funext n
    simp [MvPolynomial.eval_eq]
  rw [he, map_sum]
  apply sum_mem
  intro a ha
  rw [map_mul, map_prod]
  refine K.mul_mem (hp a ha) (prod_mem fun j _ => ?_)
  rw [map_pow]
  exact K.pow_mem (hx j) _

lemma specialized_coeff {p : Polynomial (MvPolynomial κ ℂ)} {q : κ → ℚ}
    (h : specialize q p ≠ 0) :
    ∃ i : Fin (p.natDegree + 1), MvPolynomial.eval (fun j => (q j : ℂ)) (p.coeff i.val) ≠ 0 := by
  by_contra! hn
  apply h
  ext i
  rw [specialize, coeff_map, coeff_zero]
  by_cases hi : i < p.natDegree + 1
  · exact hn ⟨i,hi⟩
  rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero]

lemma germ_root {P : Family κ} {H : ℕ → ℕ} {q : ℕ → κ → ℚ} {x : ℕ → ℂ}
    (hq : ∀ n, HeightLE (q n) (H n)) (hx : ∀ n, IsRootIn P (q n) (x n)) :
    germ x ∈ ac (constants (heightField H) (coeffs P)) := by
  classical
  have hp' : ∀ᶠ n in hyperfilter ℕ, ∃ p ∈ (P : Set (Polynomial (MvPolynomial κ ℂ))),
      specialize (q n) p ≠ 0 ∧ (specialize (q n) p).eval (x n) = 0 :=
    Eventually.of_forall hx
  obtain ⟨p,hp,hv⟩ := (Ultrafilter.eventually_exists_mem_iff P.finite_toSet).mp hp'
  let a := fun (i : Fin (p.natDegree + 1)) (n : ℕ) =>
    MvPolynomial.eval (fun j => (q n j : ℂ)) (p.coeff i.val)
  refine ac_of_array (a := fun i => germ (a i)) ?_ ?_ ?_
  · intro i
    refine germ_mv_eval (p := p.coeff i.val) (x := fun n j => (q n j : ℂ)) ?_ ?_
    · intro r hr
      exact fix_mem_constants (Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_biUnion.mpr
        ⟨i.val, Finset.mem_range.mpr i.isLt, Finset.mem_image.mpr ⟨r,hr,rfl⟩⟩⟩)
    · exact fun j => le_constants _ _ (rat_height _ (fun n => hq n j))
  · have hne : ∀ᶠ n in hyperfilter ℕ, ∃ i, a i n ≠ 0 :=
      hv.mono (fun _ h => specialized_coeff h.1)
    obtain ⟨i, hi⟩ := Ultrafilter.eventually_exists_iff.mp hne
    exact ⟨i, germ_ne_zero.mpr hi⟩
  · rw [← germ_array, germ_zero]
    filter_upwards [hv] with n hn
    have h := hn.2
    rw [specialize, eval_map, eval₂_eq_sum_range, ← Fin.sum_univ_eq_sum_range] at h
    exact h

end SEAC.Func
