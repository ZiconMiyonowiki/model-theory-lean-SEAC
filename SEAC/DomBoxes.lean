import SEAC.DomCone

/-!
# Quantitative boxes of distinct transverse solutions
-/
noncomputable section
namespace SEAC.Dom
open Filter Topology Set EAC21 MvPolynomial
open scoped Classical BigOperators
variable {ι σ : Type} [Fintype ι] [Fintype σ]

open Metric

variable {V : Set (Ambient ι)} {a : Aff ι} {P : AmbientPoly ι}

/-- The `m^n` centers in a box. -/
def boxIndex (k : ι → ℤ) (N : ℕ) {m : ℕ} (j : ι → Fin m) : ι → ℤ :=
  fun i => (N : ℤ) * m * k i + (j i).val

omit [Fintype ι] in
theorem boxIndex_injective (k : ι → ℤ) (N m : ℕ) :
    Function.Injective (boxIndex k N (m := m)) := by
  intro j l he
  funext i
  apply Fin.ext
  have h := congrFun he i
  unfold boxIndex at h
  exact_mod_cast add_left_cancel h

theorem boxIndex_dist (k : ι → ℤ) (N : ℕ) {m : ℕ} (j : ι → Fin m) :
    dist (periods (boxIndex k N j)) (((N : ℝ) * m : ℝ) • periods k) ≤ m * ‖period‖ := by
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have he : (periods (boxIndex k N j) - ((N : ℝ) * m : ℝ) • periods k) i =
      ((j i).val : ℂ) * period := by
    simp only [periods,boxIndex,Pi.sub_apply,Pi.smul_apply,Complex.real_smul]
    push_cast
    ring
  rw [he,norm_mul,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (j i).isLt.le) (norm_nonneg _)

theorem eventual_log_error (N d : ℕ) (hN : 0 < N) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ m : ℕ in atTop, 2 * logBound d (N * (m : ℝ)) ≤ D * Real.log m := by
  let B := logBound d N
  have hB : 0 < B := logBound_pos d (by exact_mod_cast hN)
  refine ⟨2 * (B + d),by positivity,?_⟩
  have hh : Tendsto (fun m : ℕ => Real.log m) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hh.eventually (eventually_ge_atTop (1 : ℝ)),eventually_gt_atTop (0 : ℕ)]
    with m hm hm'
  unfold B logBound
  rw [Real.log_mul (by positivity) (by positivity)]
  unfold B logBound at hB
  nlinarith [mul_le_mul_of_nonneg_left hm hB.le]

/-- A box records the exact integer centers, logarithmic error and a
uniform separation estimate. -/
def Box (V : Set (Ambient ι)) (a : Aff ι) (P : AmbientPoly ι) (k : ι → ℤ) (N : ℕ)
    (C : ℝ) (m : ℕ) (z : (ι → Fin m) → Aff ι) : Prop :=
  Function.Injective z ∧
  (∀ j, ‖z j‖ ≤ C * m ∧ ‖z j - periods (boxIndex k N j)‖ ≤ C * Real.log m ∧
    RelativeTransverse univ V (expMap a) (z j) ∧ polyAt P (graph (expMap a) (z j)) ≠ 0) ∧
  ∀ j l, ‖periods (boxIndex k N j) - periods (boxIndex k N l)‖ ≤ 2 * ‖z j - z l‖ ∧
    ‖z j - z l‖ ≤ 2 * ‖periods (boxIndex k N j) - periods (boxIndex k N l)‖

theorem separated {c : Aff ι} {r M : ℝ} {L : Aff ι → Aff ι} (h : Sheet V a P c r M L)
    (hr : 0 < r) (hs : 8*M ≤ r) {x y u v : Aff ι}
    (hx : x ∈ ball c r) (hy : y ∈ ball c r) (he : u + L x = x) (hf : v + L y = y) :
    ‖u - v‖ ≤ 2 * ‖x - y‖ ∧ ‖x - y‖ ≤ 2 * ‖u - v‖ := by
  have hL : ‖L x - L y‖ ≤ (1/2 : ℝ) * ‖x - y‖ :=
    (h.2.1 _ (ball_subset_closedBall hx) _ (ball_subset_closedBall hy)).trans
      (mul_le_mul_of_nonneg_right ((div_le_iff₀ hr).mpr (by linarith)) (norm_nonneg _))
  have h1 : (u-v) + (L x - L y) = x-y := by
    calc
      (u-v) + (L x - L y) = (u + L x) - (v + L y) := by abel
      _ = x-y := by rw [he,hf]
  have h2 := norm_add_le (u-v) (L x - L y)
  rw [h1] at h2
  have h3 := norm_sub_le (x-y) (L x - L y)
  rw [← eq_sub_iff_add_eq.mpr h1] at h3
  constructor <;> linarith [norm_nonneg (x-y)]


/-- At least `m^(card ι)` pairwise separated points in a box of size
linear in `m`, with logarithmic error from an explicit integer grid. -/
theorem grid (hc : ClosedIn V (univ ×ˢ torus ι)) (h : (idealOf V).IsPrime)
    (hd : Dominates univ V) (ha : a ∈ torus ι) (hp : ∃ p ∈ V, polyAt P p ≠ 0) :
    ∃ (k : ι → ℤ) (N : ℕ) (C : ℝ), 0 < N ∧ 0 < C ∧
      ∀ᶠ m : ℕ in atTop, ∃ z, Box V a P k N C m z := by
  obtain ⟨k,b,d,hb,hs⟩ := sheets hc h hd ha hp
  obtain ⟨N,hN⟩ := exists_nat_gt (2*‖period‖ / b)
  have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  have hNp : 0 < N := by exact_mod_cast hN0
  obtain ⟨D,hD,herr⟩ := eventual_log_error N d hNp
  let C := max D ((b + ‖periods k‖) * N)
  have hC : 0 < C := hD.trans_le (le_max_left _ _)
  have ht : Tendsto (fun m : ℕ => (N : ℝ) * m) atTop atTop :=
    Tendsto.const_mul_atTop hN0 tendsto_natCast_atTop_atTop
  refine ⟨k,N,C,hNp,hC,?_⟩
  filter_upwards [ht.eventually hs,herr,eventually_ge_atTop (1 : ℕ)] with m hm he hm1
  let R : ℝ := N * (m : ℝ)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hR : 0 < R := mul_pos hN0 hm0
  let c := (R : ℂ) • periods k
  obtain ⟨hs',L,hL⟩ := hm
  have hdist (j : ι → Fin m) : dist (periods (boxIndex k N j)) c ≤ b * R / 2 := by
    have h' := boxIndex_dist k N j
    change dist _ (R • periods k) ≤ _ at h'
    rw [← Complex.coe_smul] at h'
    exact h'.trans (by unfold R; nlinarith [mul_lt_mul_of_pos_right ((div_lt_iff₀ hb).mp hN) hm0])
  choose z hz hfix hdisp htr htest using fun j => hL.2.2 _ (hdist j)
  refine ⟨z,?_,?_,?_⟩
  · intro j l hj
    have h1 := hfix j
    rw [hj] at h1
    exact boxIndex_injective k N m (periods_injective (add_right_cancel (h1.trans (hfix l).symm)))
  · intro j
    refine ⟨?_,(hdisp j).trans (he.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.log_nonneg (by exact_mod_cast hm1)))),htr j,htest j⟩
    have hnorm : ‖c‖ = R * ‖periods k‖ := by
      unfold c
      rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hR.le]
    have hd' : ‖z j - c‖ < b * R := by rw [← dist_eq_norm]; exact hz j
    calc
      _ ≤ ‖z j - c‖ + ‖c‖ := norm_le_norm_sub_add _ _
      _ ≤ b * R + R * ‖periods k‖ := add_le_add hd'.le hnorm.le
      _ = (b + ‖periods k‖) * N * m := by unfold R; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hm0.le
  · exact fun j l => separated hL (mul_pos hb hR) hs' (hz j) (hz l) (hfix j) (hfix l)

end SEAC.Dom
