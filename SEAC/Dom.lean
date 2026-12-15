import SEAC.DomRay
import EACOMA.Cases

/-!
# Dominant additive projection for the complex exponential
-/
noncomputable section
namespace SEAC.Dom
open Filter Topology Set EAC21 MvPolynomial
open scoped Classical BigOperators
variable {ι σ : Type} [Fintype ι] [Fintype σ]

open EACOMA

theorem density_of_dominates {V : Set (Ambient ι)}
    (hc : ClosedIn V (univ ×ˢ torus ι)) (h : (idealOf V).IsPrime)
    (hd : Dominates univ V) : Conclusion univ V := by
  rw [conclusion_iff_test]
  intro a ha P hp
  obtain ⟨_,_,_,_,_,hg⟩ := grid hc h hd ha hp
  obtain ⟨m,⟨z,hz⟩,hm⟩ := (hg.and (eventually_gt_atTop (0 : ℕ))).exists
  let j : ι → Fin m := fun _ => ⟨0,hm⟩
  exact ⟨z j,(hz.2.1 j).2.2⟩

variable {n : ℕ} {V : Set (Ambient (Fin n))} {a : Aff (Fin n)} {P : AmbientPoly (Fin n)}

/-- Full dimension of the additive closure makes its ideal zero. -/
theorem dominates (h : Admissible V) (hd : baseDim V = n) : Dominates univ V := by
  let I := vanishingIdeal ℂ (base V)
  have : I.IsPrime := h.base_prime
  have hdim := height_add_dimension_le I
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,ringKrullDim_eq_zero_of_field,
    zero_add,Nat.card_eq_fintype_card,Fintype.card_fin] at hdim
  change (I.height : WithBot ℕ∞) + baseDim V ≤ n at hdim
  rw [hd,← WithBot.coe_natCast,← WithBot.coe_add,WithBot.coe_le_coe] at hdim
  have hbot : I = ⊥ := by
    apply Ideal.height_eq_zero_iff_eq_bot.mp
    have he : I.height + n ≤ 0 + (n : ℕ∞) := by rwa [zero_add]
    exact le_antisymm ((ENat.add_le_add_iff_right (by simp)).mp he) zero_le
  unfold I base at hbot
  rw [ideal_zarClosure] at hbot
  unfold Dominates
  rw [hbot]
  intro x _ Q hQ
  rw [Ideal.mem_bot.mp hQ,map_zero]

theorem dense (h : Admissible V) (hd : baseDim V = n) : Conclusion univ V :=
  density_of_dominates h.closed (irreduciblePoints_iff.mp h.irreducible) (dominates h hd)

theorem avoid (h : Admissible V) (hd : baseDim V = n) (ha : a ∈ torus (Fin n))
    {Z : Set (Ambient (Fin n))} (hc : ClosedIn Z V) (hl : Z ⊂ V) :
    ∃ z, RelativeTransverse univ V (expMap a) z ∧
      graph (expMap a) z ∈ V ∧ graph (expMap a) z ∉ Z := by
  obtain ⟨z,_,hz,hz',ht⟩ := conclusion_iff_avoid.mp (dense h hd) a ha Z hc hl
  exact ⟨z,ht,hz,hz'⟩

theorem boxes (h : Admissible V) (hd : baseDim V = n) (ha : a ∈ torus (Fin n))
    (hp : ∃ p ∈ V, polyAt P p ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop,
      ∃ z : (Fin n → Fin m) → Aff (Fin n), Function.Injective z ∧
        ∀ j, ‖z j‖ ≤ C * m ∧ RelativeTransverse univ V (expMap a) (z j) ∧
          polyAt P (graph (expMap a) (z j)) ≠ 0 := by
  obtain ⟨_,_,C,_,hC,hg⟩ := grid h.closed (irreduciblePoints_iff.mp h.irreducible)
    (dominates h hd) ha hp
  refine ⟨C,hC,?_⟩
  filter_upwards [hg] with m hm
  obtain ⟨z,hz⟩ := hm
  exact ⟨z,hz.1,fun j => ⟨(hz.2.1 j).1,(hz.2.1 j).2.2⟩⟩

theorem avoiding_boxes (h : Admissible V) (hd : baseDim V = n) (ha : a ∈ torus (Fin n))
    {Z : Set (Ambient (Fin n))} (hc : ClosedIn Z V) (hl : Z ⊂ V) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop,
      ∃ z : (Fin n → Fin m) → Aff (Fin n), Function.Injective z ∧
        ∀ j, ‖z j‖ ≤ C * m ∧ RelativeTransverse univ V (expMap a) (z j) ∧
          graph (expMap a) (z j) ∈ V \ Z := by
  obtain ⟨P,hZ,hP⟩ := hc.separate hl
  obtain ⟨C,hC,hb⟩ := boxes h hd ha hP
  refine ⟨C,hC,?_⟩
  filter_upwards [hb] with m hm
  obtain ⟨z,hz,he⟩ := hm
  exact ⟨z,hz,fun j => ⟨(he j).1,(he j).2.1,(he j).2.1.mem,
    fun hj => (he j).2.2 (hZ _ hj)⟩⟩


/-- Every integral direction outside a single homogeneous exceptional
set supports a tail of distinct solutions with coherent increments. -/
theorem rays (h : Admissible V) (hd : baseDim V = n) (ha : a ∈ torus (Fin n))
    (hp : ∃ p ∈ V, polyAt P p ≠ 0) :
    ∃ (D : MvPolynomial (Fin n) ℂ) (e : ℕ), D ≠ 0 ∧ D.IsHomogeneous e ∧
      ∀ k : Fin n → ℤ, k ≠ 0 → eval (periods k) D ≠ 0 →
        ∃ x, RaySolutions V a P k x := by
  obtain ⟨D,e,_,hD,hh,hg⟩ := cones h.closed (irreduciblePoints_iff.mp h.irreducible)
    (dominates h hd) ha hp
  refine ⟨D,e,hD,hh,?_⟩
  intro k hk he
  obtain ⟨_,_,_,_,hδ,_,hz⟩ := hg k hk he
  exact ⟨_,hz.ray hk hδ⟩

/-- The direction can itself be required to avoid an additional fixed
proper algebraic set in period coordinates. -/
theorem ray_avoiding (hn : 0 < n) (h : Admissible V) (hd : baseDim V = n)
    (ha : a ∈ torus (Fin n)) (hp : ∃ p ∈ V, polyAt P p ≠ 0)
    {A : MvPolynomial (Fin n) ℂ} (hA : A ≠ 0) :
    ∃ (k : Fin n → ℤ) (x : ℕ → Aff (Fin n)), k ≠ 0 ∧ eval (periods k) A ≠ 0 ∧
      RaySolutions V a P k x := by
  obtain ⟨D,_,hD,_,hg⟩ := rays h hd ha hp
  let i : Fin n := ⟨0,hn⟩
  obtain ⟨k,hk⟩ := grid_nonzero (mul_ne_zero (mul_ne_zero hD hA) (X_ne_zero i))
  rw [map_mul,map_mul,eval_X,mul_ne_zero_iff,mul_ne_zero_iff] at hk
  have hkn : k ≠ 0 := by
    intro he
    apply hk.2
    simp [he,periods]
  obtain ⟨x,hx⟩ := hg k hkn hk.1.1
  exact ⟨k,x,hkn,hk.1.2,hx⟩

theorem avoiding_ray (hn : 0 < n) (h : Admissible V) (hd : baseDim V = n)
    (ha : a ∈ torus (Fin n)) {Z : Set (Ambient (Fin n))} (hc : ClosedIn Z V) (hl : Z ⊂ V) :
    ∃ (k : Fin n → ℤ) (x : ℕ → Aff (Fin n)) (C : ℝ), k ≠ 0 ∧ 0 < C ∧
      (∀ᶠ m : ℕ in atTop, ‖x m - periods (m • k)‖ ≤ C * Real.log m ∧
        RelativeTransverse univ V (expMap a) (x m) ∧ graph (expMap a) (x m) ∈ V \ Z) ∧
      Tendsto (fun m => x (m+1) - x m) atTop (𝓝 (periods k)) ∧
      ∃ N : ℕ, Set.InjOn x (Ici N) := by
  obtain ⟨P,hZ,hP⟩ := hc.separate hl
  obtain ⟨k,x,hk,_,⟨C,hC,hx⟩,hdiff,hinj⟩ :=
    ray_avoiding hn h hd ha hP (A := 1) one_ne_zero
  refine ⟨k,x,C,hk,hC,?_,by simpa using hdiff 1,hinj⟩
  filter_upwards [hx] with m hm
  exact ⟨hm.1,hm.2.1,hm.2.1.mem,fun he => hm.2.2 (hZ _ he)⟩

end SEAC.Dom
