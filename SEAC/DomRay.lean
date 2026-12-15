import SEAC.DomGlobal

/-!
# Coherent arithmetic rays of solutions with prescribed limiting increments
-/
noncomputable section
namespace SEAC.Dom
open Filter Topology Set EAC21 MvPolynomial
open scoped Classical BigOperators
variable {ι σ : Type} [Fintype ι] [Fintype σ]

variable {V : Set (Ambient ι)} {a : Aff ι} {P : AmbientPoly ι}
variable {δ b : ℝ} {d : ℕ} {L : Aff ι → Aff ι} {z : (ι → ℤ) → Aff ι}

/-- In every integral direction off a homogeneous exceptional set there
is a single assignment of actual exponential solutions on a conical tail. -/
theorem cones (hc : ClosedIn V (univ ×ˢ torus ι)) (h : (idealOf V).IsPrime)
    (hd : Dominates univ V) (ha : a ∈ torus ι) (hp : ∃ p ∈ V, polyAt P p ≠ 0) :
    ∃ (D : MvPolynomial ι ℂ) (n d : ℕ), D ≠ 0 ∧ D.IsHomogeneous n ∧
      ∀ k : ι → ℤ, k ≠ 0 → eval (periods k) D ≠ 0 →
        ∃ (δ b : ℝ) (L : Aff ι → Aff ι) (z : (ι → ℤ) → Aff ι), 0 < δ ∧ 0 < b ∧
          LatticeCone V a P (periods k) δ b d L z := by
  obtain ⟨D,n,d,hD,hh,hl⟩ := cone_lifts hc h hd ha hp
  refine ⟨D,n,d+1,hD,hh,?_⟩
  intro k hk hn
  obtain ⟨b,R,f,L,hb,_,hL⟩ := hl k hn
  have hv : periods k ≠ 0 := by
    intro he
    exact hk (periods_injective (he.trans (by ext i; simp [periods])))
  obtain ⟨δ,z,hδ,hz⟩ := common_choice hv hb (hL.sheets ha hb)
  exact ⟨δ,b,L,z,hδ,hb,hz⟩

theorem LatticeCone.shifts {k : ι → ℤ} (h : LatticeCone V a P (periods k) δ b d L z)
    (hδ : 0 < δ) :
    ∀ i j : ι → ℤ,
      Tendsto (fun m : ℕ => z (m • k + i) - z (m • k + j)) atTop (𝓝 (periods i - periods j)) := by
  intro i j
  have ht : Tendsto (fun m : ℕ => δ * m) atTop atTop :=
    Tendsto.const_mul_atTop hδ tendsto_natCast_atTop_atTop
  have hε : Tendsto (fun m : ℕ => (2 * logBound d m / (b * m)) * ‖periods i - periods j‖)
      atTop (𝓝 0) := by
    have hl := (((logBound_sublinear d).comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul
      (2/b)).mul_const ‖periods i - periods j‖
    rw [mul_zero,zero_mul] at hl
    refine hl.congr fun m => ?_
    change (2/b) * (logBound d m / m) * _ = 2 * logBound d m / (b * m) * _
    rw [div_mul_div_comm]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hε
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,
    ht.eventually (eventually_ge_atTop ‖periods i‖),ht.eventually (eventually_ge_atTop ‖periods j‖)]
    with m hm hi hj
  have hh := hm.2 (m • k + i) (by
    rw [periods_add,periods_nsmul,ray,dist_eq_norm,add_sub_cancel_left]; exact hi)
    (m • k + j) (by
    rw [periods_add,periods_nsmul,ray,dist_eq_norm,add_sub_cancel_left]; exact hj)
  rw [periods_add,periods_add,add_sub_add_left_eq_sub] at hh
  exact hh

/-- A ray with the same chosen points for every increment, including
increments between disjoint finite blocks. -/
def RaySolutions (V : Set (Ambient ι)) (a : Aff ι) (P : AmbientPoly ι)
    (k : ι → ℤ) (x : ℕ → Aff ι) : Prop :=
  (∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop, ‖x m - periods (m • k)‖ ≤ C * Real.log m ∧
    RelativeTransverse univ V (expMap a) (x m) ∧ polyAt P (graph (expMap a) (x m)) ≠ 0) ∧
  (∀ j : ℕ, Tendsto (fun m => x (m+j) - x m) atTop (𝓝 (periods (j • k)))) ∧
  ∃ N : ℕ, Set.InjOn x (Ici N)

theorem LatticeCone.ray {k : ι → ℤ} (h : LatticeCone V a P (periods k) δ b d L z)
    (hk : k ≠ 0) (hδ : 0 < δ) :
    RaySolutions V a P k (fun m => z (m • k)) := by
  have hnear (m : ℕ) : dist (periods (m • k)) (SEAC.Dom.ray (periods k) m) ≤ δ * m := by
    rw [periods_nsmul,SEAC.Dom.ray,dist_self]
    positivity
  have he := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually h
  refine ⟨?_,?_,?_⟩
  · obtain ⟨C,hC,herr⟩ := eventual_log_error 1 d (by decide)
    simp only [Nat.cast_one,one_mul] at herr
    refine ⟨C,hC,?_⟩
    filter_upwards [he,herr] with m hm hm'
    obtain ⟨_,hn,ht,hp⟩ := hm.1 _ (hnear m)
    exact ⟨hn.trans hm',ht,hp⟩
  · intro j
    have hp0 : periods (0 : ι → ℤ) = 0 := by ext i; simp [periods]
    simpa only [add_smul,add_zero,hp0,sub_zero] using h.shifts hδ (j • k) 0
  · obtain ⟨N,hN⟩ := eventually_atTop.mp he
    refine ⟨N,?_⟩
    intro m hm n hn hmn
    have h1 := ((hN m hm).1 _ (hnear m)).1
    have h2 := ((hN n hn).1 _ (hnear n)).1
    change z (m • k) = z (n • k) at hmn
    rw [hmn] at h1
    have heq := periods_injective (add_right_cancel (h1.trans h2.symm))
    obtain ⟨i,hi⟩ : ∃ i, k i ≠ 0 := by
      by_contra! h'
      exact hk (funext h')
    have h3 := congrFun heq i
    simp only [Pi.smul_apply,nsmul_eq_mul] at h3
    exact_mod_cast mul_right_cancel₀ hi h3

end SEAC.Dom
