import SEAC.NormalRows
import SEAC.Translation

/-!
# A free strict locus has no nonzero rational additive period

No assumption on the dimension of the additive projection is needed.
We retain finitely many equations that detect every rational period.
-/

noncomputable section
namespace SEAC.Geo
open MvPolynomial

variable {ι : Type} [Fintype ι] {K : Base ℂ} {x y : ι → ℂ}

theorem fixes_normalValues {σ : ℂ ≃+* ℂ} {v : ι → ℚ}
    (hx : σ ∘ x = fun i => x i + (v i : ℂ)) (hy : σ ∘ y = y) :
    ∀ t ∈ normalValues x y v, σ t = t := by
  rintro _ ((⟨m,hm,rfl⟩|⟨m,_,rfl⟩)|⟨i,rfl⟩)
  · have he : (∑ i, (m i : ℂ) * (v i : ℂ)) = 0 := by
      exact_mod_cast (mem_normalRows v m).mp hm
    rw [← Flag.rowAdd_map,hx]
    simp only [Flag.rowAdd,mul_add,Finset.sum_add_distrib,he,add_zero]
  · rw [← Flag.rowMul_map,hy]
  · exact congrFun hy i

theorem no_direction (hK : Flag.FiniteBase K) (hf : Flag.Free K x y)
    (hs : Flag.Strict K x y) (hd : Flag.dim K x y ⊤ = Fintype.card ι)
    {v : ι → ℚ} (hv : v ≠ 0) :
    ¬ models K x y (fun i => x i + (v i : ℂ)) y := by
  intro h
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hv
  obtain ⟨σ,hσ,hx,hy⟩ := Flag.Satisfies.orbit h hK
    ((td_add_constants K x y v).trans (Flag.dim_top _ _ _).symm)
  have hfix := fixes_extend hσ (fixes_normalValues hx hy)
  exact translate_transcendental hfix (r := v j) hj
    (show σ (x j) = x j + (v j : ℂ) from congrFun hx j)
    (normal_alg hf hs hd v j)

theorem finite_equations (K : Base ℂ) (x y : ι → ℂ) :
    ∃ s : Finset (Eqn K ι), (∀ p ∈ s, aeval (Sum.elim x y) p = 0) ∧
      ∀ z w, (∀ p ∈ s, aeval (Sum.elim z w) p = 0) → models K x y z w := by
  let I := RingHom.ker (aeval (R := K) (Sum.elim x y))
  obtain ⟨s,hs⟩ := IsNoetherian.noetherian I
  change Ideal.span (s : Set (Eqn K ι)) = I at hs
  refine ⟨s, ?_, ?_⟩
  · intro p hp
    change p ∈ I
    rw [← hs]
    exact Ideal.subset_span hp
  · intro z w hz
    change I ≤ RingHom.ker (aeval (R := K) (Sum.elim z w))
    rw [← hs,Ideal.span_le]
    exact fun p hp => hz p hp

end SEAC.Geo
