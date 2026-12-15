import SEAC.GridDegree
import SEAC.GridAffine
import Mathlib.Combinatorics.Nullstellensatz

/-!
# A robust grid for avoiding a family of hypersurfaces

For each degree bound we obtain a tolerance that is inverse polynomial
in the side length. Coefficients are unrestricted and the family may
be chosen after seeing the perturbed grid.
-/

noncomputable section
namespace SEAC.Grid
open MvPolynomial
open scoped Classical

variable {ι σ κ : Type} {m D : ℕ}

theorem grid_value [Finite ι] {p : MvPolynomial ι ℂ} (hp : p ≠ 0) (hd : p.totalDegree < m) :
    ∃ j : ι → Fin m, eval (fun i => ((j i).val : ℂ)) p ≠ 0 := by
  classical
  let S := (Finset.range m).image (Nat.cast : ℕ → ℂ)
  have hc : S.card = m := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective,Finset.card_range]
  obtain ⟨s,hs,hm⟩ := Finset.exists_mem_eq_sup p.support (support_nonempty.mpr hp)
    (fun s => s.sum fun _ n => n)
  obtain ⟨x,hx,he⟩ := combinatorial_nullstellensatz_exists_eval_ne_zero p s
    (mem_support_iff.mp hs) hm (fun _ => S) (fun i => by
      rw [hc]
      exact ((monomial_le_degreeOf i hs).trans (degreeOf_le_totalDegree p i)).trans_lt hd)
  have hh (i : ι) : ∃ j : Fin m, (j.val : ℂ) = x i := by
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp (hx i)
    exact ⟨⟨j,Finset.mem_range.mp hj⟩,he⟩
  choose j hj using hh
  exact ⟨j,by rw [show (fun i => ((j i).val : ℂ)) = x from funext hj]; exact he⟩

theorem avoid_grid [Finite ι] [Fintype κ] (p : κ → MvPolynomial ι ℂ)
    (hp : ∀ k, p k ≠ 0) (hd : ∀ k, (p k).totalDegree ≤ D)
    (hm : Fintype.card κ * D < m) :
    ∃ j : ι → Fin m, ∀ k, eval (fun i => ((j i).val : ℂ)) (p k) ≠ 0 := by
  have hn : (∏ k, p k) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => hp k
  have hh : (∏ k, p k).totalDegree < m := by
    apply lt_of_le_of_lt (totalDegree_finsetProd ..)
    apply lt_of_le_of_lt (Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) => hd k))
    simpa using hm
  obtain ⟨j,hj⟩ := grid_value hn hh
  rw [map_prod,Finset.prod_ne_zero_iff] at hj
  exact ⟨j,fun k => hj k (Finset.mem_univ _)⟩

theorem avoid (ι : Type) [Fintype ι] (D : ℕ) :
    ∃ (B : ℝ) (d : ℕ), 0 ≤ B ∧ ∀ (m : ℕ) (ε : ℝ),
      0 ≤ ε → ε ≤ 1 → B * ((m : ℝ)+1)^d * ε < 1 →
      ∀ (z : (ι → Fin m) → ι → ℂ), (∀ j i, ‖((j i).val : ℂ) - z j i‖ ≤ ε) →
      ∀ {κ : Type} [Fintype κ] (p : κ → MvPolynomial ι ℂ),
        (∀ k, p k ≠ 0) → (∀ k, (p k).totalDegree ≤ D) → Fintype.card κ * D < m →
        ∃ j, ∀ k, eval (z j) (p k) ≠ 0 := by
  obtain ⟨B,d,hb,h⟩ := vanish_transfer ι D
  refine ⟨B,d,hb,?_⟩
  intro m ε he h1 hl z hz κ _ p hp hd hm
  have hn (j : ι → Fin m) (i : ι) : ‖((j i).val : ℂ)‖ ≤ (m : ℝ) := by
    rw [Complex.norm_natCast]
    exact_mod_cast (j i).isLt.le
  have ht (j : ι → Fin m) (i : ι) : ‖z j i‖ ≤ (m : ℝ) + 1 := by
    have h' := norm_sub_le ((j i).val : ℂ) (((j i).val : ℂ) - z j i)
    rw [sub_sub_cancel] at h'
    exact h'.trans (add_le_add (hn j i) ((hz j i).trans h1))
  let T (k : κ) := {j : ι → Fin m // eval (z j) (p k) = 0}
  have hh (k : κ) : ∃ q : MvPolynomial ι ℂ, q ≠ 0 ∧ q.totalDegree ≤ D ∧
      ∀ j : T k, eval (fun i => ((j.val i).val : ℂ)) q = 0 := by
    have hv : Vanish D (fun j : T k => z j.val) := ⟨_,hp k,hd k,fun j => j.property⟩
    have hw := h (m+1) ε (by simp) he hl (fun (j : T k) i => ((j.val i).val : ℤ))
      (fun j : T k => z j.val) (by
        intro j i
        rw [Int.cast_natCast]
        exact (hn j.val i).trans (le_add_of_nonneg_right zero_le_one)) (fun j => ht j.val)
      (fun j i => by rw [Int.cast_natCast]; exact hz _ _) hv
    simpa only [Vanish,Int.cast_natCast] using hw
  choose q hq hD hs using hh
  obtain ⟨j,hj⟩ := avoid_grid q hq hD hm
  exact ⟨j,fun k hk => hj k (hs k ⟨j,hk⟩)⟩

end SEAC.Grid
