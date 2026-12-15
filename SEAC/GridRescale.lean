import SEAC.GridAvoid
import SEAC.Candidates

/-!
# Rescaling perturbed lattices in a cone

All affine changes use the same origin and scale on the whole grid.
-/

noncomputable section
namespace SEAC.Grid
open EAC21 MvPolynomial Filter

variable {ι : Type} {m : ℕ}

theorem normalize {o : Aff ι} {s : ℂ} (hs : s ≠ 0) {ε : ℝ}
    (z : (ι → Fin m) → Aff ι)
    (hz : ∀ j i, ‖z j i - (o i + s * ((j i).val : ℂ))‖ ≤ ε * ‖s‖) :
    ∃ w : (ι → Fin m) → Aff ι, (∀ j i, ‖((j i).val : ℂ) - w j i‖ ≤ ε) ∧
      ∀ j i, o i + s * w j i = z j i := by
  let w (j : ι → Fin m) (i : ι) := (z j i - o i) / s
  have hw (j : ι → Fin m) (i : ι) : o i + s * w j i = z j i := by
    dsimp [w]
    rw [mul_div_cancel₀ _ hs,add_sub_cancel]
  refine ⟨w,?_,hw⟩
  intro j i
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hs)
  rw [norm_sub_rev,← norm_mul]
  have he : (w j i - ((j i).val : ℂ)) * s =
      z j i - (o i + s * ((j i).val : ℂ)) := by
    rw [← hw j i]
    ring
  rw [he]
  exact hz j i

theorem rescale (ι : Type) [Fintype ι] (D : ℕ) :
    ∃ (B : ℝ) (d : ℕ), 0 ≤ B ∧ ∀ (m : ℕ) (ε : ℝ),
      0 ≤ ε → ε ≤ 1 → B * ((m : ℝ)+1)^d * ε < 1 →
      ∀ (o : Aff ι) (s : ℂ), s ≠ 0 → ∀ (z : (ι → Fin m) → Aff ι),
      (∀ j i, ‖z j i - (o i + s * ((j i).val : ℂ))‖ ≤ ε * ‖s‖) →
      ∀ {κ : Type} [Fintype κ] (p : κ → MvPolynomial ι ℂ),
        (∀ k, p k ≠ 0) → (∀ k, (p k).totalDegree ≤ D) → Fintype.card κ * D < m →
        ∃ j, ∀ k, eval (z j) (p k) ≠ 0 := by
  obtain ⟨B,d,hb,h⟩ := avoid ι D
  refine ⟨B,d,hb,?_⟩
  intro m ε he h1 ht o s hs z hz κ _ p hp hd hm
  obtain ⟨w,hw,heq⟩ := normalize hs z hz
  obtain ⟨j,hj⟩ := h m ε he h1 ht w hw (fun k => translate o s (p k))
    (fun k => translate_ne_zero o hs (hp k))
    (fun k => (translate_degree o s (p k)).trans (hd k)) hm
  refine ⟨j,fun k => ?_⟩
  specialize hj k
  rwa [eval_translate,show (fun i => o i + s * w j i) = z j from funext (heq j)] at hj

def center (k : ι → ℤ) (R N : ℕ) (j : ι → Fin m) : ι → ℤ :=
  R • k + N • (fun i => ((j i).val : ℤ))

theorem center_apply (k : ι → ℤ) (R N : ℕ) (j : ι → Fin m) (i : ι) :
    Dom.periods (center k R N j) i =
      Dom.ray (Dom.periods k) R i + (N * Dom.period : ℂ) * ((j i).val : ℂ) := by
  rw [center,Dom.periods_add,Dom.periods_nsmul,Dom.periods_nsmul]
  simp only [Dom.ray,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Dom.periods,Int.cast_natCast,
    Complex.ofReal_natCast]
  ring

theorem center_dist [Fintype ι] (k : ι → ℤ) (R N : ℕ) (j : ι → Fin m) :
    dist (Dom.periods (center k R N j)) (Dom.ray (Dom.periods k) R) ≤
      N * ‖Dom.period‖ * m := by
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Pi.sub_apply,center_apply,add_sub_cancel_left,norm_mul,norm_mul,
    Complex.norm_natCast,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast (j i).isLt.le) (by positivity)

end SEAC.Grid
