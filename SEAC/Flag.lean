import SEAC.FlagMatrixRank
import SEAC.FlagRelative

/-!
# Finite-parameter reduction of equal-dimensional tuples to strict points

The equations and the prescribed translate use the original parameters.
The relative bases and the three families of free strict points are
explicit hypotheses of the final theorem.
-/

noncomputable section
namespace SEAC.Flag
open Set Cardinal
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ]

open IntermediateField

variable {K : Base} {X Y a : ι → ℂ} {P : Submodule ℚ ℂ → Prop}

theorem Strict.gap (hs : Strict K X Y) (U : Lattice ι)
    (hp : 0 < rank U) (hu : rank U < Fintype.card ι) :
    (rank U : Cardinal) + 1 ≤ dim K X Y U := by
  rw [Cardinal.natCast_add_one_le_iff]
  apply lt_of_le_of_ne ((rotund_iff_all _ _ _).mp hs.1 U)
  intro he
  apply hs.2
  refine ⟨integral (rational U),⟨sat_integral _,?_⟩,?_,?_⟩
  · rw [dim_sat,rank_sat,he]
  · rwa [rank_sat]
  · rwa [rank_sat]

theorem Strict.matrix_gap (hs : Strict K X Y) (hy : ∀ i, Y i ≠ 0)
    (M : Matrix κ ι ℤ) (hp : 0 < M.rank) (hu : M.rank < Fintype.card ι) :
    (M.rank : Cardinal) + 1 ≤
      td K (range (rowAdd X ∘ M) ∪ range (rowMul Y ∘ M)) := by
  rw [rank_matrix] at hp hu ⊢
  rw [← matrix_projection K X hy M]
  exact hs.gap _ hp hu

def paramField (s : Set ℂ) (a : ι → ℂ) : Base := adjoin ℚ (s ∪ range a)

theorem finiteBase_parameters {s : Set ℂ} (hs : s.Finite) (a : ι → ℂ) :
    FiniteBase (paramField s a) := by
  have h := hs.union (finite_range a)
  have hf : (adjoin ℚ (s ∪ range a)).FG := ⟨h.toFinset,by rw [Set.Finite.coe_toFinset]⟩
  have := IntermediateField.essFiniteType_iff.mpr hf
  exact trdeg_lt_aleph0 ℚ (adjoin ℚ (s ∪ range a))

theorem finiteReduction (ext : RelativeExtensions P)
    (low : RelativePointInput P (fun _ p => p ≤ 2))
    (full : RelativePointInput P (fun n p => p = n))
    (four : RelativePointInput P (fun n p => n = 4 ∧ p = 3))
    {s : Set ℂ} (hs : s.Finite) (ha : ∀ i, a i ≠ 0) (hy : ∀ i, Y i ≠ 0)
    (hf : Free (paramField s a) X Y) (hr : QRotund (paramField s a) X Y)
    (hd : qDim (paramField s a) X Y ⊤ = Fintype.card ι) (hc : QCases (paramField s a) X Y) :
    ∃ z : ι → ℂ, (∃ σ : ℂ ≃+* ℂ, (∀ t ∈ s, σ t = t) ∧ (∀ i, σ (a i) = a i) ∧
        σ ∘ X = z ∧ σ ∘ Y = a * (Complex.exp ∘ z)) ∧
      Satisfies (paramField s a) X Y z (a * (Complex.exp ∘ z)) ∧
      td (paramField s a) (range z ∪ range (a * (Complex.exp ∘ z))) = Fintype.card ι := by
  have hka (i : ι) : a i ∈ paramField s a :=
    subset_adjoin ℚ (s ∪ range a) (.inr (mem_range_self i))
  have hks : s ⊆ paramField s a := subset_union_left.trans (subset_adjoin _ _)
  obtain ⟨z,⟨σ,hσ,hx,hy'⟩,he⟩ := (relativeReduction ext low full four
    (finiteBase_parameters hs a) ha hka hy hf hr hd hc).generic
  rw [qDim,integral_top] at hd
  refine ⟨z,⟨σ,fun t ht => hσ t (hks ht),fun i => hσ _ (hka i),hx,hy'⟩,?_,he.trans hd⟩
  rw [← hy',← hx]
  exact hσ.satisfies _ _

end SEAC.Flag
