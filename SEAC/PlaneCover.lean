import SEAC.RatBox

/-!
# Two subpolynomial lists covering the exceptional affine branch

A nonempty set of pivots produces a nonzero slope. With no pivots the
exponential of every coordinate comes from a fixed tuple of parameters
and a bounded denominator for the residual period.
-/

noncomputable section
namespace SEAC.Pos
open Filter Func Geo MvPolynomial
open scoped Classical

variable {ι η : Type} [Fintype ι] [Fintype η] {K : Geo.Base ℂ}
  {A : Submodule ℚ ℂ} {x y z : ι → ℂ} {a : η → ℂ}
  {s : Finset ι} {q : ι → s ⊕ η → ℚ} {r : ι → ℚ}

def levels (a : η → ℂ) (N : ℕ) : Finset ℂ :=
  ((box η N) ×ˢ (rationals N)).image fun p => Complex.exp (dot a p.1 + p.2 • Rel.tau)

theorem levels_slow (a : η → ℂ) {g : ℕ → ℕ} (hg : Slow g) :
    Slow fun n => (levels a (g n)).card := by
  apply ((box_slow η hg).mul (rat_slow hg)).mono
  refine Eventually.of_forall fun n => ?_
  exact Finset.card_image_le.trans_eq (Finset.card_product _ _)

omit [Fintype ι] in
theorem Table.level_of_empty (h : Table A a z s q r) [IsEmpty s]
    {N : ℕ} (hb : ∀ i, HeightLE (q i) N ∧ (r i).den ≤ N) (i : ι) :
    Complex.exp (z i) ∈ levels a N := by
  obtain ⟨t,ht,he⟩ := residue (hb i).2
  have hq : q i ∘ Sum.inr ∈ box η N := box_mem (fun j => (hb i).1 (.inr j))
  refine Finset.mem_image.mpr ⟨(q i ∘ Sum.inr,t),Finset.mem_product.mpr ⟨hq,ht⟩,?_⟩
  change Complex.exp (dot a (q i ∘ Sum.inr) + t • Rel.tau) = _
  rw [h.eqn i,dot_sum,show dot (subtuple z s) (q i ∘ Sum.inl) = 0 by simp [dot],
    zero_add,Complex.exp_add,Complex.exp_add,he]

theorem cover_plane (hA : GoodSpace A)
    (hy : ∀ i, IsAlgebraic (Algebra.adjoin K (Set.range x)) (y i)) :
    ∃ (Q : Eqn K ι) (S : ℕ → Finset (ι → ℚ)) (T : ℕ → Finset ℂ),
      aeval (Sum.elim x y) Q ≠ 0 ∧ Slow (fun n => (S n).card + (T n).card) ∧
      ∀ (R : ℕ) (z : ι → ℂ), Candidate x y Q z → PlaneAt K x y A z → ‖z‖ ≤ R →
        (∃ v ∈ S R, v ≠ 0 ∧ models K x y (fun i => z i + (v i : ℂ)) (Complex.exp ∘ z)) ∨
          ∀ i, Complex.exp (z i) ∈ T R := by
  obtain ⟨η,inst,a,ha⟩ := parameters hA
  obtain ⟨Q,P,hQ,hP⟩ := plane_family (η := η) hy
  choose f hf hb using position_bound ha P
  let g := fun n => Finset.univ.sup (fun s => f s n)
  have hg : Slow g := Slow.sup _ f (fun i _ => hf i)
  refine ⟨Q,fun n => box ι (g n),fun n => levels a (g n),hQ,
    (box_slow ι hg).add (levels_slow a hg),fun R z hz hp hR => ?_⟩
  obtain ⟨s,q,r,h⟩ := table ha z
  have ht := hb s z q r h (hP A a ha z s q r h hz hp) R hR
  have hle : f s R ≤ g R := Finset.le_sup (f := fun s => f s R) (Finset.mem_univ s)
  have he (i : ι) : HeightLE (q i) (g R) ∧ (r i).den ≤ g R :=
    ⟨fun j => ⟨((ht i).1 j).1.trans hle,((ht i).1 j).2.trans hle⟩,(ht i).2.trans hle⟩
  rcases isEmpty_or_nonempty s with hn|hn
  · exact .inr (h.level_of_empty he)
  · obtain ⟨j⟩ := hn
    exact .inl ⟨direction q j,box_mem (fun i => (he i).1 (.inl j)),h.dir_ne ha j,
      h.on_line ha hp j⟩

end SEAC.Pos
