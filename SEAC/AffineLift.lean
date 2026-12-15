import SEAC.Locus

/-!
# Converting field equations to actual complex varieties

The variables of the input polynomial use OMA's additive-first convention.
Each polynomial is transported to the EAC21 convention exactly once.
-/

noncomputable section
namespace SEAC.Geo
open EAC21 MvPolynomial

variable {ι : Type} {K : Base ℂ} {F : Type} [Field F] [Algebra ℂ F]
  {X Y : ι → ℂ}

abbrev Eqn (K : Base ℂ) (ι : Type) := MvPolynomial (ι ⊕ ι) K

def liftEqn (P : Eqn K ι) : AmbientPoly ι :=
  rename (Equiv.sumComm ι ι) (MvPolynomial.map (algebraMap K ℂ) P)

theorem coord_flip (p : Ambient ι) :
    coords p ∘ (Equiv.sumComm ι ι) = Sum.elim p.1 p.2 := by
  funext i
  cases i <;> rfl

theorem liftEqn_eval (P : Eqn K ι) (p : Ambient ι) :
    polyAt (liftEqn P) p = aeval (Sum.elim p.1 p.2) P := by
  rw [polyAt,liftEqn,eval_rename,coord_flip,eval_map]
  rfl

theorem liftEqn_field (P : Eqn K ι) (f : ℂ →+* F)
    (hf : ∀ c ∈ K, f c = algebraMap ℂ F c) (p : Ambient ι) :
    aeval (f ∘ coords p) (liftEqn P) = f (aeval (Sum.elim p.1 p.2) P) := by
  have he : (algebraMap ℂ F).comp (algebraMap K ℂ) = f.comp (algebraMap K ℂ) := by
    ext x
    exact (hf x x.2).symm
  rw [liftEqn, aeval_rename, Function.comp_assoc, coord_flip, aeval_def, eval₂_map, he,
    aeval_def, eval₂_comp_left]

variable [Fintype ι]

theorem lift_locus {f : ℂ →+* F} (hf : ∀ c ∈ K, f c = algebraMap ℂ F c)
    {p : Ambient ι} (hp : p.2 ∈ torus ι) (P : Eqn K ι) :
    aeval (Sum.elim p.1 p.2) P = 0 ↔
      ∀ q ∈ locus (f ∘ coords p), aeval (Sum.elim q.1 q.2) P = 0 := by
  have hy (i : ι) : (f ∘ coords p) (Sum.inl i) ≠ 0 :=
    (map_ne_zero_iff f f.injective).mpr (hp i)
  have he := realizes_locus hy (liftEqn P)
  rw [liftEqn_field _ _ hf, map_eq_zero_iff _ f.injective] at he
  rw [he, Set.forall_mem_image]
  simp only [← liftEqn_eval, polyAt]

/-- The complex variety obtained this way has exactly the prescribed
equations over K and a dominant first projection. -/
theorem dominant_locus (hx : AlgebraicIndependent K X) (hy : ∀ i, Y i ≠ 0) :
    ∃ V : Set (Ambient ι), ClosedIn V (Set.univ ×ˢ torus ι) ∧
      IrreduciblePoints (coords '' V) ∧ Dominates Set.univ V ∧
        ∀ P : Eqn K ι, aeval (Sum.elim X Y) P = 0 ↔
          ∀ q ∈ V, aeval (Sum.elim q.1 q.2) P = 0 := by
  obtain ⟨F, hF, hA, f,hf,hi⟩ := fresh_embedding hx
  let p : Ambient ι := (X,Y)
  have h₀ (i : ι) : (f ∘ coords p) (Sum.inl i) ≠ 0 :=
    (map_ne_zero_iff f f.injective).mpr (hy i)
  exact ⟨_,locus_closed _,irreduciblePoints_iff.mpr (locus_prime h₀),
    locus_dominates h₀ hi,lift_locus hf (p := p) hy⟩

end SEAC.Geo
