import SEAC.FreshField

/-!
# The torus locus of a tuple

Taking the torus part does not lose a polynomial relation. This follows
by multiplying by all the multiplicative coordinates before using the
Nullstellensatz.
-/

noncomputable section
namespace SEAC.Geo
open MvPolynomial EAC21

variable {ι : Type} [Fintype ι] {F : Type} [Field F] [Algebra ℂ F]
  {x : ι ⊕ ι → F}

def locus (x : ι ⊕ ι → F) : Set (Ambient ι) :=
  {p | p.2 ∈ torus ι ∧ coords p ∈ zeroLocus ℂ (RingHom.ker (aeval (R := ℂ) x))}

omit [Fintype ι] in
theorem locus_mem {p : Ambient ι} (hp : p ∈ locus x) {P : AmbientPoly ι}
    (h : aeval x P = 0) : polyAt P p = 0 := by
  rw [polyAt, ← aeval_eq_eval]
  exact hp.2 P (RingHom.mem_ker.mpr h)

omit [Fintype ι] in
theorem locus_closed (x : ι ⊕ ι → F) : ClosedIn (locus x) (Set.univ ×ˢ torus ι) := by
  refine ⟨fun p hp => ⟨Set.mem_univ _,hp.1⟩,fun p hp H => ⟨hp.2,?_⟩⟩
  intro P hP
  rw [aeval_eq_eval]
  exact H P fun _ h => locus_mem h (RingHom.mem_ker.mp hP)

theorem realizes_locus (h : ∀ i, x (.inl i) ≠ 0) : Realizes (coords '' locus x) x := by
  intro P
  rw [Set.forall_mem_image]
  refine ⟨fun hp _ hq => locus_mem hq hp,fun hp => ?_⟩
  let I := RingHom.ker (aeval (R := ℂ) x)
  let T : AmbientPoly ι := ∏ i, X (Sum.inl i)
  have hi : T * P ∈ vanishingIdeal ℂ (zeroLocus ℂ I) := by
    apply mem_poly_ideal.mpr
    intro z hz
    rw [map_mul]
    by_cases ht : ∀ i, z (Sum.inl i) ≠ 0
    · have hq : decode z ∈ locus x := ⟨ht, (encode_decode z).symm ▸ hz⟩
      have H := hp hq
      rw [encode_decode] at H
      rw [H, mul_zero]
    · push Not at ht
      obtain ⟨i,hi⟩ := ht
      have hT : eval z T = 0 := by
        rw [show T = ∏ i : ι, X (R := ℂ) (Sum.inl (β := ι) i) from rfl,map_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [eval_X, hi])
      rw [hT,zero_mul]
  have hj : I.IsPrime := RingHom.ker_isPrime _
  rw [vanishingIdeal_zeroLocus_eq_radical, hj.radical] at hi
  have he : aeval x (T * P) = 0 := RingHom.mem_ker.mp hi
  rw [map_mul] at he
  exact (mul_eq_zero.mp he).resolve_left (by
    simp only [T, map_prod, aeval_X]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => h i))

theorem locus_prime (h : ∀ i, x (.inl i) ≠ 0) :
    (vanishingIdeal ℂ (coords '' locus x)).IsPrime := by
  have he : vanishingIdeal ℂ (coords '' locus x) = RingHom.ker (aeval (R := ℂ) x) := by
    ext P
    rw [RingHom.mem_ker, (realizes_locus h).eval_iff]
  rw [he]
  exact RingHom.ker_isPrime _

theorem locus_dominates (h : ∀ i, x (.inl i) ≠ 0)
    (hi : AlgebraicIndependent ℂ (x ∘ Sum.inr)) :
    Dominates Set.univ (locus x) := by
  intro z _ P hP
  have hm : Realizes (Prod.fst '' locus x) (x ∘ Sum.inr) :=
    Good.project (g := Prod.fst) (fun i =>
      Good.coord (V := locus x) (e := coords) (x := x) (Sum.inr i)) (realizes_locus h)
  rw [algebraicIndependent_iff.mp hi P ((hm.eval_iff P).mpr hP),map_zero]

end SEAC.Geo
