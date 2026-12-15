import SEAC.GridScale

/-!
# Quantitative avoidance for dominant additive projection

Given a degree bound D there is a fixed exponent b. At every sufficiently
large integer m one can avoid any prescribed family of fewer than m/D
hypersurfaces while obtaining an actual solution of size at most m^b.
-/

noncomputable section
namespace SEAC.Geo
open Filter EAC21 MvPolynomial Grid
open scoped Topology

variable {ι : Type} [Fintype ι] [Nonempty ι] {K : Base ℂ} {x y : Aff ι}

theorem avoid_polynomials (hx : AlgebraicIndependent K x) (hy : ∀ i, y i ≠ 0)
    {P : Eqn K ι} (hp : aeval (Sum.elim x y) P ≠ 0) (D : ℕ) :
    ∃ b : ℕ, ∀ᶠ m : ℕ in atTop,
      ∀ {κ : Type} [Fintype κ] (p : κ → MvPolynomial ι ℂ),
        (∀ k, p k ≠ 0) → (∀ k, (p k).totalDegree ≤ D) → Fintype.card κ * D < m →
        ∃ z, Candidate x y P z ∧ ‖z‖ ≤ (m : ℝ)^b ∧ ∀ k, eval z (p k) ≠ 0 := by
  obtain ⟨k,δ,N,_,hδ,hc⟩ := candidate_cone hx hy hp
  obtain ⟨B,d,hB,ht⟩ := Grid.rescale ι D
  let c := Dom.periods k
  have htend : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hper : 0 < ‖Dom.period‖ := norm_pos_iff.mpr Dom.period_ne
  have hlarge : Tendsto (fun m : ℕ => (m : ℝ)^(d+5)) atTop atTop :=
    (tendsto_pow_atTop (by omega : d+5 ≠ 0)).comp htend
  refine ⟨d+6,?_⟩
  filter_upwards [htend.eventually (eventually_ge_atTop 1),
    htend.eventually (eventually_gt_atTop (B * 2^d)),
    (htend.const_mul_atTop hδ).eventually (eventually_ge_atTop ‖Dom.period‖),
    (htend.const_mul_atTop hper).eventually (eventually_ge_atTop (loss N (d+5))),
    htend.eventually (eventually_ge_atTop (loss N (d+5) + δ + ‖c‖)),
    hlarge.eventually hc] with m hm h1 h2 h3 h4 h5
  intro κ _ p hne hd hcard
  have hm' : 0 < (m : ℝ) := zero_lt_one.trans_le hm
  have hm0 : m ≠ 0 := Nat.ne_of_gt (by exact_mod_cast hm')
  let R := m^(d+5)
  let T := m^(d+3)
  let J := center (m := m) k R T
  have hg (j : ι → Fin m) :
      dist (Dom.periods (J j)) (Dom.ray c ((m : ℝ)^(d+5))) ≤ δ * (m : ℝ)^(d+5) := by
    have hc' := center_dist k R T j
    unfold R T at hc'
    rw [Nat.cast_pow,Nat.cast_pow] at hc'
    exact hc'.trans (power_space d hm'.le h2)
  choose z he hv using fun j => h5 (J j) (hg j)
  let ε := ((m : ℝ)^(d+1))⁻¹
  let s := (T : ℂ) * Dom.period
  have hs : s ≠ 0 := mul_ne_zero (by
    unfold T
    exact_mod_cast (pow_ne_zero (d+3) hm0)) Dom.period_ne
  have hε (j : ι → Fin m) (i : ι) :
      ‖z j i - (Dom.ray c R i + s * ((j i).val : ℂ))‖ ≤ ε * ‖s‖ := by
    unfold c s
    rw [← center_apply]
    apply (norm_le_pi_norm (z j - Dom.periods (J j)) i).trans
    apply (he j).trans
    rw [norm_mul,Complex.norm_natCast]
    unfold T
    rw [Nat.cast_pow]
    exact power_error N d hm h3
  have hε' : ε ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hm)
  obtain ⟨j,hj⟩ := ht m ε (by unfold ε; positivity) hε' (power_test hm hB h1)
    _ _ hs z hε p hne hd hcard
  exact ⟨z j,hv j,trial_norm N d hm h4 (hg j) (he j),hj⟩

end SEAC.Geo
