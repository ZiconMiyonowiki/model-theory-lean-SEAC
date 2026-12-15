import SEAC.FuncUniform
import Mathlib.LinearAlgebra.FreeModule.PID

/-! Uniform coefficient control for any prescribed finite set of exponents
and a basis of the full integral kernel. -/

open Polynomial
noncomputable section
namespace SEAC.Func

open Filter

variable {ι κ : Type} [Fintype ι]

theorem products_with (P : Family κ) (M : Finset (ι → ℤ)) :
    ∃ D : ℕ, ∀ (H : ℕ) (q : κ → ℚ) (y : ι → ℂ),
      HeightLE q H → (∀ i, IsRootIn P q (y i)) →
        ∀ m ∈ M, IsAlgebraic ℚ (mon y m) → Controlled H D (mon y m) := by
  classical
  by_contra! h
  choose H q y hq hy m hm ha hb using h
  have hM : ∀ᶠ n in hyperfilter ℕ, ∃ w ∈ (M : Set (ι → ℤ)), m n = w :=
    Eventually.of_forall fun n => ⟨m n, hm n, rfl⟩
  obtain ⟨w,_,hw⟩ := (Ultrafilter.eventually_exists_mem_iff M.finite_toSet).mp hM
  have halg (i) := germ_root hq (x := fun n => y n i) (fun n => hy n i)
  obtain ⟨D,hD⟩ := lift_control halg w (hw.mono fun n hn => hn ▸ ha n)
  have hle : ∀ᶠ n in hyperfilter ℕ, D ≤ n :=
    (eventually_ge_atTop D).filter_mono Nat.hyperfilter_le_atTop
  obtain ⟨n, hmn, hn, he⟩ := (hw.and (hle.and hD)).exists
  apply hb n
  rw [hmn]
  exact he.mono hn

lemma basis_rows (M : Submodule ℤ (ι → ℤ)) :
    ∃ B : Finset (ι → ℤ), LinearIndependent ℤ (Subtype.val : B → (ι → ℤ)) ∧
      Submodule.span ℤ (B : Set (ι → ℤ)) = M := by
  classical
  obtain ⟨d,b⟩ := M.basisOfPid (Pi.basisFun ℤ ι)
  let v := M.subtype ∘ b
  let B := Finset.univ.image v
  have hB : Set.range v = (B : Set (ι → ℤ)) := by simp [B]
  have hv : LinearIndependent ℤ v := b.linearIndependent.map' M.subtype (Submodule.ker_subtype _)
  refine ⟨B, hv.linearIndepOn_id' hB, ?_⟩
  rw [← hB]
  unfold v
  rw [Set.range_comp, Submodule.span_image, b.span_eq, Submodule.map_subtype_top]

lemma basis_with (split : ∀ p : ℂ[X], p.Splits) (P : Family κ) :
    ∃ T : Finset (Finset (ι → ℤ)), ∃ D : ℕ, ∀ H : ℕ, ∀ q : κ → ℚ, ∀ y : ι → ℂ,
      HeightLE q H → (∀ i, y i ≠ 0) → (∀ i, IsRootIn P q (y i)) →
      ∃ B ∈ T, LinearIndependent ℤ (Subtype.val : B → (ι → ℤ)) ∧
        (∀ m, IsAlgebraic ℚ (mon y m) ↔ m ∈ Submodule.span ℤ (B : Set (ι → ℤ))) ∧
        ∀ b ∈ B, Controlled H D (mon y b) := by
  classical
  obtain ⟨U,_,hu⟩ := uniform_with (ι := ι) split P
  choose B hi hs using (fun A : Finset (ι → ℤ) => basis_rows (Submodule.span ℤ (A : Set (ι → ℤ))))
  let T := U.image B
  obtain ⟨D, hD⟩ := products_with P (T.biUnion id)
  refine ⟨T,D,fun H q y hq hnz hy => ?_⟩
  obtain ⟨A,hA,he,_⟩ := hu H q y hq hnz hy
  have hmem : B A ∈ T := Finset.mem_image.mpr ⟨A,hA,rfl⟩
  refine ⟨B A,hmem,hi A,?_,?_⟩
  · intro m
    rw [hs]
    exact he m
  · intro b hb
    apply hD H q y hq hy b (Finset.mem_biUnion.mpr ⟨B A,hmem,hb⟩)
    rw [he, ← hs]
    exact Submodule.subset_span hb

end SEAC.Func
