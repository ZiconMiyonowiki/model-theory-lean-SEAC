import SEAC.CurveLocus
import SEAC.CurveAnnuli
import SEAC.Slow
import SEAC.CurveFree

/-!
# Exponential points over additive curves

For any prescribed principal open there are at least m distinct
solutions of polynomially bounded norm for every sufficiently large m.
The input point has its additive block first, as in `Geo.Candidate`.
-/

noncomputable section
namespace SEAC.Curve
open Set EAC21 MvPolynomial Filter SEAC.Geo
open scoped Classical

variable {ι : Type} [Fintype ι] {K : Flag.Base} {X Y : ι → ℂ}

/-- Keep the real-radius exponents for the count and the height separate. -/
theorem candidate_annuli (hy : ∀ i, Y i ≠ 0) (hf : Flag.Free K X Y)
    (hd : Flag.dim K X Y ⊤ = Fintype.card ι) (ha : Flag.adim K X = 1)
    {P : Eqn K ι} (hp : aeval (Sum.elim X Y) P ≠ 0) :
    ∃ (d D : ℕ) (c A : ℝ), 0 < d ∧ d ≤ D ∧ 0 < c ∧ 0 < A ∧
      ∀ᶠ R : ℝ in atTop, ∃ S : Finset (ι → ℂ), c * R ^ d ≤ (S.card : ℝ) ∧
        ∀ z ∈ S, Candidate X Y P z ∧ ‖z‖ ≤ A * R ^ D := by
  obtain ⟨B,V,Z,h,hpr,hZ,hlt,H⟩ := candidate_on_locus hy hf hd ha hp
  obtain ⟨d,D,c,A,h₁,h₂,h₃,h₄,ht⟩ := bounded_annuli h hpr 1 (fun _ => one_ne_zero) hZ hlt
  refine ⟨d,D,c,A,h₁,h₂,h₃,h₄,?_⟩
  filter_upwards [ht] with R hR
  obtain ⟨S,hs,hz⟩ := hR
  refine ⟨S,hs,fun z hmem => ?_⟩
  obtain ⟨⟨htr,hne⟩,hb⟩ := hz z hmem
  exact ⟨H z htr.mem hne,hb⟩

theorem candidates (hy : ∀ i, Y i ≠ 0) (hf : Flag.Free K X Y)
    (hd : Flag.dim K X Y ⊤ = Fintype.card ι) (ha : Flag.adim K X = 1)
    {P : Eqn K ι} (hp : aeval (Sum.elim X Y) P ≠ 0) :
    ∃ b : ℕ, ∀ᶠ m : ℕ in atTop, ∃ S : Finset (ι → ℂ), m ≤ S.card ∧
      ∀ z ∈ S, Candidate X Y P z ∧ ‖z‖ ≤ ((m ^ b : ℕ) : ℝ) := by
  obtain ⟨_,_,_,_,hd',_,hc,_,ht⟩ := candidate_annuli hy hf hd ha hp
  exact integer_scale hd' hc ht

theorem avoid (hy : ∀ i, Y i ≠ 0) (hf : Flag.Free K X Y)
    (hd : Flag.dim K X Y ⊤ = Fintype.card ι) (ha : Flag.adim K X = 1)
    {P : Eqn K ι} (hp : aeval (Sum.elim X Y) P ≠ 0) :
    ∃ b : ℕ, ∀ᶠ m : ℕ in atTop, ∀ T : Finset (ι → ℂ), T.card < m →
      ∃ z, Candidate X Y P z ∧ ‖z‖ ≤ ((m ^ b : ℕ) : ℝ) ∧ z ∉ T := by
  obtain ⟨b,h⟩ := candidates hy hf hd ha hp
  refine ⟨b,?_⟩
  filter_upwards [h] with m hm T hT
  obtain ⟨S,hs,hz⟩ := hm
  obtain ⟨z,he,hn⟩ := finite_avoid hs hT
  exact ⟨z,(hz z he).1,(hz z he).2,hn⟩

theorem avoid_slow (hy : ∀ i, Y i ≠ 0) (hf : Flag.Free K X Y)
    (hd : Flag.dim K X Y ⊤ = Fintype.card ι) (ha : Flag.adim K X = 1)
    {P : Eqn K ι} (hp : aeval (Sum.elim X Y) P ≠ 0) :
    ∃ b : ℕ, ∀ f : ℕ → ℕ, Slow f →
      ∀ᶠ m : ℕ in atTop, ∀ T : Finset (ι → ℂ), T.card ≤ f (m ^ b) →
        ∃ z, Candidate X Y P z ∧ ‖z‖ ≤ ((m ^ b : ℕ) : ℝ) ∧ z ∉ T := by
  obtain ⟨b,h⟩ := avoid hy hf hd ha hp
  refine ⟨b,fun f hslow => ?_⟩
  filter_upwards [h,hslow.below b] with m hm hb T hT
  exact hm T (hT.trans_lt (hb _ le_rfl))

variable [IsAlgClosed K] {A : Submodule ℚ ℂ}

/-- After deleting a subpower list of points in A to the n, there are
still polynomially many generic points in every prescribed principal open. -/
theorem generic_points (sc : Flag.RelativeSC K A)
    (hy : ∀ i, Y i ≠ 0) (hf : Flag.Free K X Y) (hs : Flag.Strict K X Y)
    (hd : Flag.dim K X Y ⊤ = Fintype.card ι) (ha : Flag.adim K X = 1)
    (cover : ∃ (P : Eqn K ι) (T : ℕ → Finset (ι → ℂ)),
      aeval (Sum.elim X Y) P ≠ 0 ∧ Slow (fun n => (T n).card) ∧
      ∀ (n : ℕ) z, Candidate X Y P z → (∀ i, z i ∈ A) → ‖z‖ ≤ (n : ℝ) → z ∈ T n)
    {R : Eqn K ι} (hR : aeval (Sum.elim X Y) R ≠ 0) :
    ∃ b : ℕ, ∀ᶠ m : ℕ in atTop, ∃ S : Finset (ι → ℂ), m ≤ S.card ∧
      ∀ z ∈ S, Candidate X Y R z ∧ ‖z‖ ≤ ((m ^ b : ℕ) : ℝ) ∧
        LinearIndependent ℚ (A.mkQ ∘ z) ∧
        Flag.td K (range z ∪ range (Complex.exp ∘ z)) = Fintype.card ι := by
  obtain ⟨P,T,hP,hslow,hcover⟩ := cover
  obtain ⟨Q,hQ,hgen⟩ := generic_open hy hf hs hd ha
  have hp : aeval (Sum.elim X Y) (P * Q * R) ≠ 0 := by
    rw [map_mul,map_mul]
    exact mul_ne_zero (mul_ne_zero hP hQ) hR
  obtain ⟨b,hb⟩ := candidates hy hf hd ha hp
  have ht : Tendsto (fun m : ℕ => m ^ 2) atTop atTop := tendsto_pow_atTop (by decide)
  refine ⟨2*b,?_⟩
  filter_upwards [ht.eventually hb,hslow.below (2*b),eventually_ge_atTop 2] with m hm hT hm'
  obtain ⟨S,hS,hz⟩ := hm
  let N := m ^ (2*b)
  have hc : (T N).card < m := hT N le_rfl
  refine ⟨S \ T N,?_,?_⟩
  · have hle : 2*m ≤ m^2 := by rw [sq]; exact Nat.mul_le_mul_right _ hm'
    exact le_trans (by omega) (Finset.le_card_sdiff (T N) S)
  · intro z hmem
    obtain ⟨hzS,hzT⟩ := Finset.mem_sdiff.mp hmem
    obtain ⟨⟨hmod,htest⟩,hn⟩ := hz z hzS
    rw [map_mul,map_mul,mul_ne_zero_iff,mul_ne_zero_iff] at htest
    have hn' : ‖z‖ ≤ (N : ℝ) := by unfold N; rw [pow_mul]; exact hn
    have hout : ¬ ∀ i, z i ∈ A := fun h => hzT (hcover N z ⟨hmod,htest.1.1⟩ h hn')
    exact ⟨⟨hmod,htest.2⟩,hn',hgen z hmod htest.1.2 A sc hout⟩

theorem generic_point (sc : Flag.RelativeSC K A)
    (hy : ∀ i, Y i ≠ 0) (hf : Flag.Free K X Y) (hs : Flag.Strict K X Y)
    (hd : Flag.dim K X Y ⊤ = Fintype.card ι) (ha : Flag.adim K X = 1)
    (cover : ∃ (P : Eqn K ι) (T : ℕ → Finset (ι → ℂ)),
      aeval (Sum.elim X Y) P ≠ 0 ∧ Slow (fun n => (T n).card) ∧
      ∀ (n : ℕ) z, Candidate X Y P z → (∀ i, z i ∈ A) → ‖z‖ ≤ (n : ℝ) → z ∈ T n) :
    ∃ z : ι → ℂ, Flag.Satisfies K X Y z (Complex.exp ∘ z) ∧
      Flag.td K (range z ∪ range (Complex.exp ∘ z)) = Fintype.card ι := by
  obtain ⟨b,hb⟩ := generic_points sc hy hf hs hd ha cover (R := 1) (by simp)
  obtain ⟨m,⟨S,hc,hz⟩,hm⟩ := (hb.and (eventually_gt_atTop 0)).exists
  obtain ⟨z,hmem⟩ := Finset.card_pos.mp (hm.trans_le hc)
  exact ⟨z,(hz z hmem).1.1,(hz z hmem).2.2.2⟩

theorem solved (sc : Flag.RelativeSC K A) (hK : Flag.FiniteBase K)
    (hy : ∀ i, Y i ≠ 0) (hf : Flag.Free K X Y) (hs : Flag.Strict K X Y)
    (hd : Flag.dim K X Y ⊤ = Fintype.card ι) (ha : Flag.adim K X = 1)
    (cover : ∃ (P : Eqn K ι) (T : ℕ → Finset (ι → ℂ)),
      aeval (Sum.elim X Y) P ≠ 0 ∧ Slow (fun n => (T n).card) ∧
      ∀ (n : ℕ) z, Candidate X Y P z → (∀ i, z i ∈ A) → ‖z‖ ≤ (n : ℝ) → z ∈ T n) : Flag.Solved K X Y := by
  obtain ⟨z,hz,ht⟩ := generic_point sc hy hf hs hd ha cover
  obtain ⟨σ,hσ,hx,hy'⟩ := hz.orbit hK (ht.trans hd.symm)
  rw [← hx] at hy'
  exact ⟨σ,hσ,fun i => congrFun hy' i⟩

end SEAC.Curve
