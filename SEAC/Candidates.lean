import SEAC.AffineLift
import SEAC.Dom

/-!
# Actual exponential solutions of all the equations of a parameter tuple

The assumption concerns the additive coordinates alone. We retain a
single nonvanishing condition as well as every equation over K.
-/

noncomputable section
namespace SEAC.Geo
open Filter EAC21 MvPolynomial Dom
open scoped Topology

variable {ι : Type} {K : Base ℂ} {x y : ι → ℂ}

def models (K : Base ℂ) (x y z w : ι → ℂ) : Prop :=
  ∀ Q : Eqn K ι, aeval (Sum.elim x y) Q = 0 → aeval (Sum.elim z w) Q = 0

def Candidate (x y : ι → ℂ) (P : Eqn K ι) (z : ι → ℂ) : Prop :=
  models K x y z (Complex.exp ∘ z) ∧ aeval (Sum.elim z (Complex.exp ∘ z)) P ≠ 0

variable [Fintype ι]

theorem candidate_locus (hx : AlgebraicIndependent K x) (hy : ∀ i, y i ≠ 0)
    {P : Eqn K ι} (hp : aeval (Sum.elim x y) P ≠ 0) :
    ∃ V : Set (Ambient ι), ClosedIn V (Set.univ ×ˢ torus ι) ∧
      (vanishingIdeal ℂ (coords '' V)).IsPrime ∧ Dominates Set.univ V ∧
      (∃ p ∈ V, polyAt (liftEqn P) p ≠ 0) ∧
      ∀ z, RelativeTransverse Set.univ V (expMap 1) z →
        polyAt (liftEqn P) (graph (expMap 1) z) ≠ 0 → Candidate x y P z := by
  obtain ⟨V,hc,hi,hd,he⟩ := dominant_locus hx hy
  refine ⟨V,hc,irreduciblePoints_iff.mp hi,hd,?_,?_⟩
  · by_contra! h
    exact hp ((he P).mpr fun q hq => by rw [← liftEqn_eval, h q hq])
  · intro z hz hne
    have hm : graph (expMap 1) z = (z,Complex.exp ∘ z) :=
      Prod.ext rfl (funext fun i => one_mul _)
    refine ⟨fun Q hQ => (he Q).mp hQ (z,Complex.exp ∘ z) (hm ▸ hz.mem),?_⟩
    rw [hm, liftEqn_eval] at hne
    exact hne

theorem candidate_boxes (hx : AlgebraicIndependent K x) (hy : ∀ i, y i ≠ 0)
    {P : Eqn K ι} (hp : aeval (Sum.elim x y) P ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop,
      ∃ z : (ι → Fin m) → Aff ι, Function.Injective z ∧
        ∀ j, ‖z j‖ ≤ C * m ∧ Candidate x y P (z j) := by
  obtain ⟨V,hc,hV,hd,hne,H⟩ := candidate_locus hx hy hp
  obtain ⟨_,_,C,_,hC,hg⟩ := grid hc hV hd (show (1 : Aff ι) ∈ torus ι from fun _ => one_ne_zero) hne
  refine ⟨C,hC,?_⟩
  filter_upwards [hg] with m hm
  obtain ⟨z,hz⟩ := hm
  exact ⟨z,hz.1,fun j => ⟨(hz.2.1 j).1, H _ (hz.2.1 j).2.2.1 (hz.2.1 j).2.2.2⟩⟩

theorem candidate_cone [Nonempty ι] (hx : AlgebraicIndependent K x) (hy : ∀ i, y i ≠ 0)
    {P : Eqn K ι} (hp : aeval (Sum.elim x y) P ≠ 0) :
    ∃ (k : ι → ℤ) (δ : ℝ) (d : ℕ), k ≠ 0 ∧ 0 < δ ∧ ∀ᶠ R : ℝ in atTop,
      ∀ j : ι → ℤ, dist (Dom.periods j) (ray (Dom.periods k) R) ≤ δ * R →
        ∃ z, ‖z - Dom.periods j‖ ≤ 2 * logBound d R ∧ Candidate x y P z := by
  obtain ⟨V,hc,hV,hd,hne,H⟩ := candidate_locus hx hy hp
  obtain ⟨D,_,d,hD,_,hg⟩ := cones hc hV hd
    (show (1 : Aff ι) ∈ torus ι from fun _ => one_ne_zero) hne
  obtain ⟨i⟩ := (inferInstance : Nonempty ι)
  obtain ⟨k,hk⟩ := grid_nonzero (mul_ne_zero hD (X_ne_zero i))
  rw [map_mul,eval_X,mul_ne_zero_iff] at hk
  have hkn : k ≠ 0 := by
    intro he
    apply hk.2
    simp [he,Dom.periods]
  obtain ⟨δ,b,L,z,hδ,_,hz⟩ := hg k hkn hk.1
  refine ⟨k,δ,d,hkn,hδ,?_⟩
  filter_upwards [hz] with R hR
  intro j hj
  obtain ⟨_,hb',ht,hq⟩ := hR.1 j hj
  exact ⟨z j,hb',H _ ht hq⟩

end SEAC.Geo
