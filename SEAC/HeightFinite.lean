import SEAC.HeightField

/-!
# Uniform finiteness across number fields

The degree bound and the bound on all archimedean conjugates determine
one finite set of complex numbers, valid for every field of that degree.
-/

noncomputable section
namespace SEAC.Height
open Set Polynomial NumberField _root_.Height
open scoped Classical IntermediateField


def coeffBound (D : ℕ) (B : ℝ) : ℕ :=
  Nat.ceil (max B 1 ^ D * D.choose (D / 2))

def rootPool (D : ℕ) (B : ℝ) : Set ℂ :=
  ⋃ (f : ℤ[X]) (_ : f.natDegree ≤ D ∧ ∀ i, f.coeff i ∈
    Set.Icc (-(coeffBound D B : ℤ)) (coeffBound D B : ℤ)), f.rootSet ℂ

theorem finite_rootPool (D : ℕ) (B : ℝ) : (rootPool D B).Finite :=
  Polynomial.bUnion_roots_finite (algebraMap ℤ ℂ) D
    (Set.finite_Icc (-(coeffBound D B : ℤ)) (coeffBound D B : ℤ))

variable {K : Type*} [Field K] [NumberField K]

theorem mem_rootPool {D : ℕ} (hd : Module.finrank ℚ K ≤ D)
    {x : K} (hx : IsIntegral ℤ x) {B : ℝ} (hb : ∀ σ : K →+* ℂ, ‖σ x‖ ≤ B)
    (σ : K →+* ℂ) : σ x ∈ rootPool D B := by
  have he := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hx
  simp only [rootPool, Set.mem_iUnion]
  refine ⟨minpoly ℤ x, ⟨?_, fun i => ?_⟩, ?_⟩
  · rw [← (minpoly.monic hx).natDegree_map (algebraMap ℤ ℚ), ← he]
    exact (minpoly.natDegree_le x).trans hd
  · rw [Set.mem_Icc, ← abs_le, ← @Int.cast_le ℝ]
    refine (Eq.trans_le ?_ (Embeddings.coeff_bdd_of_norm_le hb i)).trans ?_
    · rw [he, Polynomial.coeff_map, eq_intCast, Int.norm_cast_rat, Int.norm_eq_abs, Int.cast_abs]
    · apply le_trans _ (Nat.le_ceil _)
      gcongr
      · exact le_max_right _ 1
      · exact (Nat.choose_le_choose _ hd).trans (Nat.choose_le_middle _ _)
  · exact mem_rootSet.mpr ⟨minpoly.ne_zero hx,minpoly.aeval_algHom ℤ σ.toIntAlgHom x⟩

theorem small_mem_rootPool {D : ℕ} (hd : Module.finrank ℚ K ≤ D)
    {x : K} (h : logHeight₁ x < Real.log 2) (σ : K →+* ℂ) :
    σ x ∈ rootPool D 2 := by
  have h₂ : mulHeight₁ x < 2 :=
    (Real.log_lt_log_iff (mulHeight₁_pos x) zero_lt_two).mp h
  exact mem_rootPool hd (integral_of_mulHeight_lt_two h₂)
    (fun φ => (norm_le_mulHeight x φ).trans h₂.le) σ

end SEAC.Height
