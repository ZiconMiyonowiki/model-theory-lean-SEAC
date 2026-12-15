import SEAC.FlagFresh
import SEAC.FlagLine
import SEAC.FlagOrbit

/-!
# The arithmetic obstruction when one side of a new pair is fixed
-/

noncomputable section
namespace SEAC.Flag
open Set Cardinal
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ]

open IntermediateField

variable {K : Base} {A : Submodule ℚ ℂ} {X Y : ι → ℂ}
variable {U : Lattice ι} {v : Row ι} {x y : ℂ}

theorem transcendental_enlarge (hx : IsAlgebraic K x) (hy : Transcendental K y) :
    Transcendental (enlarge K {x}) y := by
  intro h
  apply td_nonzero (S := {x} ∪ {y}) (Or.inr (mem_singleton y)) hy
  have h1 : td K {x} = 0 :=
    td_eq_zero (fun _ hz => (mem_singleton_iff.mp hz).symm ▸ hx)
  have h2 : td (enlarge K {x}) {y} = 0 :=
    td_eq_zero (fun _ hz => (mem_singleton_iff.mp hz).symm ▸ h)
  rw [td_tower,h1,h2,add_zero]

theorem transport_fixed {t : ℂ} (ht : IsAlgebraic K t)
    (hx : Transcendental K x) (hy : Transcendental K y) :
    ∃ σ : ℂ ≃+* ℂ, Fixes σ K ∧ σ t = t ∧ σ x = y := by
  obtain ⟨σ,hσ,e⟩ := transport (transcendental_enlarge ht hx) (transcendental_enlarge ht hy)
  exact ⟨σ,hσ.small (le_enlarge K {t}),hσ _ (subset_enlarge K {t} (mem_singleton _)),e⟩

omit [Fintype κ] in
theorem projection_mem {g : Rows κ ι} (hg : LinearMap.range g = U) (i : κ) :
    projA g X i ∈ values X Y U ∧ projM g Y i ∈ values X Y U := by
  have hm : g (Pi.single i 1) ∈ U := hg.le ⟨_,rfl⟩
  exact ⟨.inl ⟨_,hm,rfl⟩,.inr ⟨_,hm,rfl⟩⟩

theorem RelativeSC.fresh_pair (sc : RelativeSC K A) (hy : ∀ i, Y i ≠ 0)
    (hf : Free K X Y) (hc : Critical K X Y U) (h : Realized X Y U)
    (hv : fresh U v) {t : ℂ} (ht : t = rowAdd X v ∨ Complex.exp t = rowMul Y v) :
    ¬ (IsAlgebraic (enlarge K (values X Y U)) t ∧
      IsAlgebraic (enlarge K (values X Y U)) (Complex.exp t)) := by
  rintro ⟨ha,he⟩
  obtain ⟨g,hi,hg⟩ := basis_rows U
  let z := put t (projA g X)
  have hsc := sc.2 z (sc.independent hy hf h hv hi hg ht)
  have him := projection_mem (X := X) (Y := Y) hg
  have hu : td K (range z ∪ range (Complex.exp ∘ z)) ≤ dim K X Y U := by
    apply td_le_alg
    rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
    · cases i with
      | none => exact ha
      | some i =>
        exact alg_mem (subset_adjoin K (values X Y U) (him i).1)
    · cases i with
      | none => exact he
      | some i =>
        change IsAlgebraic _ (Complex.exp (projA g X i))
        rw [h.projection hg]
        exact alg_mem (subset_adjoin K (values X Y U) (him i).2)
  have ht' := hsc.trans hu
  rw [hc.2,Fintype.card_option,Fintype.card_fin,Nat.cast_le] at ht'
  exact Nat.not_succ_le_self _ ht'

theorem realize_fixed (hy : y ≠ 0)
    (one : ¬ (IsAlgebraic K x ∧ IsAlgebraic K y))
    (ha : IsAlgebraic K x ∨ IsAlgebraic K y)
    (hnew : ∀ t, t = x ∨ Complex.exp t = y →
      ¬ (IsAlgebraic K t ∧ IsAlgebraic K (Complex.exp t))) :
    ∃ σ : ℂ ≃+* ℂ, Fixes σ K ∧ σ y = Complex.exp (σ x) := by
  rcases ha with hx|hy'
  · have ht : Transcendental K y := fun h => one ⟨hx,h⟩
    have he : Transcendental K (Complex.exp x) := fun h => hnew x (.inl rfl) ⟨hx,h⟩
    obtain ⟨σ,hσ,e,e'⟩ := transport_fixed hx ht he
    exact ⟨σ,hσ,by rw [e,e']⟩
  · have ht : Transcendental K x := fun h => one ⟨h,hy'⟩
    have he : Transcendental K (Complex.log y) := by
      intro h
      exact hnew _ (.inr (Complex.exp_log hy)) ⟨h,by rwa [Complex.exp_log hy]⟩
    obtain ⟨σ,hσ,e,e'⟩ := transport_fixed hy' ht he
    exact ⟨σ,hσ,by rw [e,e',Complex.exp_log hy]⟩

end SEAC.Flag
