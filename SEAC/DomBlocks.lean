import SEAC.DomBoxes

/-!
# Simultaneous shifts and quantitative asymptotic period differences
-/
noncomputable section
namespace SEAC.Dom
open Filter Topology Set EAC21 MvPolynomial
open scoped Classical BigOperators
variable {ι σ : Type} [Fintype ι] [Fintype σ]

open Metric

variable {V : Set (Ambient ι)} {a : Aff ι} {P : AmbientPoly ι}

theorem Sheet.error {c : Aff ι} {r M : ℝ} {L : Aff ι → Aff ι} (h : Sheet V a P c r M L)
    (hr : 0 < r) (hM : 0 ≤ M) (hs : 8*M ≤ r) {x y u v : Aff ι}
    (hx : x ∈ ball c r) (hy : y ∈ ball c r) (he : u + L x = x) (hf : v + L y = y) :
    ‖(x-y) - (u-v)‖ ≤ (2*M/r) * ‖u-v‖ := by
  have hxy := (separated h hr hs hx hy he hf).2
  have heq : (x-y) - (u-v) = L x - L y := by
    calc
      (x-y) - (u-v) = (u + L x - (v + L y)) - (u-v) := by rw [he,hf]
      _ = _ := by abel
  rw [heq]
  refine (h.2.1 _ (ball_subset_closedBall hx) _ (ball_subset_closedBall hy)).trans
    ((mul_le_mul_of_nonneg_left hxy (div_nonneg hM hr.le)).trans ?_)
  exact le_of_eq (by ring)

omit [Fintype ι] in
theorem periods_add (j k : ι → ℤ) : periods (j + k) = periods j + periods k := by
  funext i
  simp [periods,add_mul]

omit [Fintype ι] in
theorem periods_nsmul (m : ℕ) (k : ι → ℤ) :
    periods (m • k) = ((m : ℝ) : ℂ) • periods k := by
  funext i
  simp [periods,mul_assoc]

/-- There is a fixed cone with a choice of solutions on all integer shifts
of length at most `b*m`. Any difference of solutions is approximated by
the exact period difference, with relative error tending to zero uniformly. -/
theorem shifts (hc : ClosedIn V (univ ×ˢ torus ι)) (h : (idealOf V).IsPrime)
    (hd : Dominates univ V) (ha : a ∈ torus ι) (hp : ∃ p ∈ V, polyAt P p ≠ 0) :
    ∃ (k : ι → ℤ) (b C : ℝ) (ε : ℕ → ℝ) (z : ℕ → (ι → ℤ) → Aff ι),
      0 < b ∧ 0 < C ∧ Tendsto ε atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop,
          (∀ i, ‖periods i‖ ≤ b*m →
            RelativeTransverse univ V (expMap a) (z m i) ∧
            polyAt P (graph (expMap a) (z m i)) ≠ 0 ∧
            ‖z m i - periods (m • k + i)‖ ≤ C * Real.log m) ∧
          (∀ i, ‖periods i‖ ≤ b*m → ∀ j, ‖periods j‖ ≤ b*m →
            ‖z m i - z m j - (periods i - periods j)‖ ≤ ε m * ‖periods i - periods j‖) := by
  obtain ⟨k,b,d,hb,hs⟩ := sheets hc h hd ha hp
  let ε : ℕ → ℝ := fun m => 2 * logBound d m / (b * m)
  have hε : Tendsto ε atTop (𝓝 0) := by
    have hl := ((logBound_sublinear d).comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul
      (2/b)
    rw [mul_zero] at hl
    refine hl.congr fun m => ?_
    change (2/b) * (logBound d m / m) = 2 * logBound d m / (b * m)
    rw [div_mul_div_comm]
  obtain ⟨C,hC,herr⟩ := eventual_log_error 1 d (by decide)
  simp only [Nat.cast_one,one_mul] at herr
  let S (m : ℕ) := (8 * logBound d m ≤ b * m ∧
    ∃ L, Sheet V a P (((m : ℝ) : ℂ) • periods k) (b * m) (logBound d m) L)
  have hsel (m : ℕ) (hm : S m) :
      ∃ L, Sheet V a P (((m : ℝ) : ℂ) • periods k) (b * m) (logBound d m) L := hm.2
  choose! L hL using hsel
  have hx (m : ℕ) (i : ι → ℤ) (hm : S m) (hi : ‖periods i‖ ≤ b/2 * m) :
      ∃ x ∈ ball (((m : ℝ) : ℂ) • periods k) (b * m), periods (m • k + i) + L m x = x ∧
        ‖x - periods (m • k + i)‖ ≤ 2 * logBound d m ∧ RelativeTransverse univ V (expMap a) x ∧
        polyAt P (graph (expMap a) x) ≠ 0 := by
    apply (hL m hm).2.2
    rw [periods_add,periods_nsmul,dist_eq_norm,add_sub_cancel_left]
    linarith
  choose! z hz hf hdisp htr hne using hx
  refine ⟨k,b/2,C,ε,z,by positivity,hC,hε,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hs,herr,
    eventually_ge_atTop (1 : ℕ)] with m hm he hm1
  have hM : 1 ≤ (m : ℝ) := by exact_mod_cast hm1
  refine ⟨fun i hi => ⟨htr m i hm hi,hne m i hm hi,(hdisp m i hm hi).trans he⟩,?_⟩
  intro i hi j hj
  have he' := (hL m hm).error (by positivity) (logBound_pos d hM).le hm.1
    (hz m i hm hi) (hz m j hm hj) (hf m i hm hi) (hf m j hm hj)
  rw [periods_add,periods_add,add_sub_add_left_eq_sub] at he'
  exact he'


/-- One family works for every fixed integer direction and every finite
number of adjacent shifts. No fresh choice of points is made for different
directions. -/
theorem adjacent (hc : ClosedIn V (univ ×ˢ torus ι)) (h : (idealOf V).IsPrime)
    (hd : Dominates univ V) (ha : a ∈ torus ι) (hp : ∃ p ∈ V, polyAt P p ≠ 0) :
    ∃ (k : ι → ℤ) (C : ℝ) (z : ℕ → (ι → ℤ) → Aff ι), 0 < C ∧
      (∀ i, ∀ᶠ m : ℕ in atTop,
        RelativeTransverse univ V (expMap a) (z m i) ∧
        polyAt P (graph (expMap a) (z m i)) ≠ 0 ∧
        ‖z m i - periods (m • k + i)‖ ≤ C * Real.log m) ∧
      ∀ i v : ι → ℤ, Tendsto (fun m => z m (i+v) - z m i) atTop (𝓝 (periods v)) := by
  obtain ⟨k,b,C,ε,z,hb,hC,hε,hz⟩ := shifts hc h hd ha hp
  have ht : Tendsto (fun m : ℕ => b * m) atTop atTop :=
    Tendsto.const_mul_atTop hb tendsto_natCast_atTop_atTop
  refine ⟨k,C,z,hC,?_,?_⟩
  · intro i
    filter_upwards [hz,ht.eventually (eventually_ge_atTop ‖periods i‖)] with m hm hi
    exact hm.1 _ hi
  · intro i v
    have hε' := hε.mul_const ‖periods v‖
    rw [zero_mul] at hε'
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hε'
    filter_upwards [hz,ht.eventually (eventually_ge_atTop ‖periods i‖),
      ht.eventually (eventually_ge_atTop ‖periods (i+v)‖)] with m hm hi hiv
    have h' := hm.2 _ hiv _ hi
    rw [periods_add,add_sub_cancel_left] at h'
    exact h'

end SEAC.Dom
