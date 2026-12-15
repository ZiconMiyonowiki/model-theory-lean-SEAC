import SEAC.DomCoherent
import SEAC.DomBlocks

/-!
# A single choice of transverse points on an infinite lattice cone
-/
noncomputable section
namespace SEAC.Dom
open Filter Topology Set EAC21 MvPolynomial
open scoped Classical BigOperators
variable {ι σ : Type} [Fintype ι] [Fintype σ]

open Metric

variable {V : Set (Ambient ι)} {P : AmbientPoly ι} {a : Aff ι}
variable {v u : Aff ι} {b δ R S : ℝ} {d : ℕ} {L : Aff ι → Aff ι}

theorem ray_norm (v : Aff ι) (hR : 0 ≤ R) : ‖ray v R‖ = R * ‖v‖ := by
  rw [ray,norm_smul,Complex.norm_real,Real.norm_of_nonneg hR]

/-- Two balls meeting the same lattice point have comparable scales,
after shrinking the aperture. -/
theorem comparable (hv : v ≠ 0) (hδ : δ ≤ ‖v‖/4)
    (hR : 0 < R) (hS : 0 < S) (hu : dist u (ray v R) ≤ δ*R)
    (hu' : dist u (ray v S) ≤ δ*S) : S ≤ 2*R := by
  have hv' := norm_pos_iff.mpr hv
  have h1 : S * ‖v‖ ≤ δ*S + ‖u‖ := by
    rw [← ray_norm _ hS.le]
    rw [dist_comm,dist_eq_norm] at hu'
    exact (norm_le_norm_sub_add _ u).trans (add_le_add hu' le_rfl)
  have h2 : ‖u‖ ≤ δ*R + R*‖v‖ := by
    rw [← ray_norm _ hR.le]
    rw [dist_eq_norm] at hu
    exact (norm_le_norm_sub_add _ _).trans (add_le_add hu le_rfl)
  apply le_of_mul_le_mul_right _ hv'
  nlinarith [mul_le_mul_of_nonneg_right hδ hR.le,mul_le_mul_of_nonneg_right hδ hS.le]

theorem in_other_ball (hv : v ≠ 0) (hb : 0 < b)
    (hδ : δ ≤ ‖v‖/4) (hδ' : δ ≤ b/8)
    (hR : 0 < R) (hS : 0 < S) (hu : dist u (ray v R) ≤ δ*R)
    (hu' : dist u (ray v S) ≤ δ*S) {z : Aff ι} (hz : ‖z-u‖ ≤ b*S/4) :
    z ∈ ball (ray v R) (b*R) := by
  have hle := comparable hv hδ hR hS hu hu'
  have hBR := mul_pos hb hR
  rw [← dist_eq_norm] at hz
  apply mem_ball.mpr
  linarith [dist_triangle z u (ray v R),mul_le_mul_of_nonneg_left hle hb.le,
    mul_le_mul_of_nonneg_right hδ' hR.le]

/-- One assignment for the entire infinite cone, including joint
estimates on the difference of every pair in any large common ball.
The function outside these lattice points is unrestricted. -/
def LatticeCone (V : Set (Ambient ι)) (a : Aff ι) (P : AmbientPoly ι) (v : Aff ι)
    (δ b : ℝ) (d : ℕ) (L : Aff ι → Aff ι) (z : (ι → ℤ) → Aff ι) : Prop :=
  ∀ᶠ R : ℝ in atTop,
    (∀ j, dist (periods j) (ray v R) ≤ δ*R →
      periods j + L (z j) = z j ∧ ‖z j - periods j‖ ≤ 2 * logBound d R ∧
      RelativeTransverse univ V (expMap a) (z j) ∧ polyAt P (graph (expMap a) (z j)) ≠ 0) ∧
    ∀ i, dist (periods i) (ray v R) ≤ δ*R → ∀ j, dist (periods j) (ray v R) ≤ δ*R →
      ‖z i - z j - (periods i - periods j)‖ ≤
        (2 * logBound d R / (b*R)) * ‖periods i - periods j‖

theorem common_choice (hv : v ≠ 0) (hb : 0 < b)
    (h : ∀ᶠ R : ℝ in atTop, 8 * logBound d R ≤ b*R ∧
      Sheet V a P (ray v R) (b*R) (logBound d R) L) :
    ∃ (δ : ℝ) (z : (ι → ℤ) → Aff ι), 0 < δ ∧ LatticeCone V a P v δ b d L z := by
  obtain ⟨R₀,hR₀⟩ := eventually_atTop.mp ((eventually_ge_atTop (1 : ℝ)).and h)
  let δ := min (‖v‖/4) (b/8)
  have hδ : δ ≤ ‖v‖/4 := min_le_left _ _
  have hδ' : δ ≤ b/8 := min_le_right _ _
  have hδ0 : 0 < δ := lt_min (div_pos (norm_pos_iff.mpr hv) (by norm_num)) (by positivity)
  let T (j : ι → ℤ) := ∃ R : ℝ, R₀ ≤ R ∧ dist (periods j) (ray v R) ≤ δ*R
  have hchoose (j : ι → ℤ) (hj : T j) :
      ∃ z, periods j + L z = z ∧ RelativeTransverse univ V (expMap a) z ∧
        polyAt P (graph (expMap a) z) ≠ 0 ∧
        ∀ R : ℝ, R₀ ≤ R → dist (periods j) (ray v R) ≤ δ*R →
          z ∈ ball (ray v R) (b*R) ∧ ‖z - periods j‖ ≤ 2 * logBound d R := by
    obtain ⟨S,hS,hs⟩ := hj
    obtain ⟨hS1,hsm,hL⟩ := hR₀ S hS
    have hS0 := zero_lt_one.trans_le hS1
    obtain ⟨z,_,he,hz,ht,hp⟩ := hL.2.2 j (by
      nlinarith [mul_le_mul_of_nonneg_right hδ' hS0.le])
    refine ⟨z,he,ht,hp,?_⟩
    intro R hR hr
    obtain ⟨hR1,hrm,hL'⟩ := hR₀ R hR
    have hR0 := zero_lt_one.trans_le hR1
    have hx := in_other_ball hv hb hδ hδ' hR0 hS0 hr hs
      (show ‖z - periods j‖ ≤ b*S/4 by linarith)
    obtain ⟨x,hy,he',hz',_⟩ := hL'.2.2 j (by
      nlinarith [mul_le_mul_of_nonneg_right hδ' hR0.le])
    have hxy := (separated hL' (mul_pos hb hR0) hrm hx hy he he').2
    have hzx : z = x := by simpa [sub_eq_zero] using hxy
    exact ⟨hx,hzx.symm ▸ hz'⟩
  choose! z hfix htr htest hnear using hchoose
  refine ⟨δ,z,hδ0,?_⟩
  filter_upwards [eventually_ge_atTop R₀] with R hR
  obtain ⟨hR1,hrm,hL⟩ := hR₀ R hR
  have hR0 := zero_lt_one.trans_le hR1
  have hmem (j : ι → ℤ) (hj : dist (periods j) (ray v R) ≤ δ*R) : T j := ⟨R,hR,hj⟩
  refine ⟨fun j hj => ⟨hfix j (hmem j hj),(hnear j (hmem j hj) R hR hj).2,
    htr j (hmem j hj),htest j (hmem j hj)⟩,?_⟩
  intro i hi j hj
  exact hL.error (mul_pos hb hR0) (logBound_pos d hR1).le hrm
    (hnear i (hmem i hi) R hR hi).1 (hnear j (hmem j hj) R hR hj).1
    (hfix i (hmem i hi)) (hfix j (hmem j hj))

end SEAC.Dom
