import SEAC.AxPivot
import SEAC.AxDeriv
import SEAC.AxDegree

/-!
# Uniform finite index choices at a bad point

The rational relation rank supplies distinct integer pivots. On the
other side the relative Schanuel estimate supplies a set of coordinate
differentials admitting independent dual derivations.
-/

noncomputable section
namespace SEAC.Ax
open Set Cardinal Module Submodule
open EAC21.Arc
open scoped Classical
open SEAC.Flag

variable {ι α : Type} [Fintype ι] [Fintype α] {K : Base} {A : Submodule ℚ ℂ}
    {z : ι → ℂ}

def Frame (K : Base) (s : Finset ι) (t : Finset (ι ⊕ ι)) (z y : ι → ℂ) : Prop :=
  s.card < Fintype.card ι ∧ s.card ≤ t.card ∧
  (∀ j : ↥(sᶜ), ∃ m : Row ι, m j ≠ 0 ∧ (∀ k : ↥(sᶜ), j ≠ k → m k = 0) ∧
    rowAdd z m ∈ K ∧ rowMul y m ∈ K) ∧
  (∀ j : t, ∃ D : Derivation K ℂ ℂ, ∀ i : t, D (Sum.elim z y i.val) =
    if i = j then 1 else 0)

theorem find_coordinates (K : Base) (x : α → ℂ) :
    ∃ t : Finset α, td K (range x) ≤ t.card ∧
      ∀ j : t, ∃ D : Derivation K ℂ ℂ, ∀ i : t, D (x i) = if i = j then 1 else 0 := by
  obtain ⟨s,f,hi,he⟩ := basis_from_generators K x
  let t := (range f).toFinset
  have ht (i : α) : i ∈ t ↔ i ∈ range f := Set.mem_toFinset
  have hh (i : t) : ∃ j, f j = i.val := (ht _).mp i.property
  choose g hg using hh
  have hi' : Function.Injective g := fun i j h => Subtype.ext
    ((hg i).symm.trans ((congrArg f h).trans (hg j)))
  have hx : AlgebraicIndependent K (fun i : t => x i) := by
    have h := hi.comp g hi'
    simpa only [Function.comp_def,hg] using h
  let f' (i : s) : t := ⟨f i,(ht _).mpr (mem_range_self _)⟩
  have hf' : Function.Injective f' := fun i j h => hi.injective
    (congrArg x (congrArg Subtype.val h))
  refine ⟨t,he.symm.le.trans ((mk_le_of_injective hf').trans_eq ?_),?_⟩
  · rw [mk_fintype,Fintype.card_coe]
  · intro j
    exact prescribed_derivation hx (fun i => if i = j then 1 else 0)

theorem find_frame (sc : RelativeSC K A)
    (hn : ¬ LinearIndependent ℚ (A.mkQ ∘ z)) :
    ∃ (s : Finset ι) (t : Finset (ι ⊕ ι)), Frame K s t z (Complex.exp ∘ z) := by
  obtain ⟨s,hi,hm,_⟩ := select_columns (M := ℚ) (A.mkQ ∘ z)
  have hlt : s.card < Fintype.card ι := by
    apply lt_of_le_of_ne (Finset.card_le_univ s)
    intro he
    have hu : s = Finset.univ := Finset.eq_univ_of_card s he
    apply hn
    let p : ι → (s : Set ι) := fun i => ⟨i,by simp [hu]⟩
    exact hi.comp p (fun _ _ e => congrArg Subtype.val e)
  let y := Complex.exp ∘ z
  let x := Sum.elim z y
  obtain ⟨t,ht,hD⟩ := find_coordinates K x
  have hc : (s.card : Cardinal) ≤ td K (range x) := by
    have hsc := sc.2 (fun i : s => z i) hi
    rw [Fintype.card_coe] at hsc
    apply hsc.trans
    apply td_mono
    rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact ⟨.inl i.val,rfl⟩
    · exact ⟨.inr i.val,rfl⟩
  refine ⟨s,t,hlt,by exact_mod_cast hc.trans ht,?_,?_⟩
  · intro j
    obtain ⟨m,hj,h0,he⟩ := rational_to_int s hm j
    exact ⟨m,hj,h0,(sc.1 _ he).1,by rw [row_exp]; exact (sc.1 _ he).2⟩
  · intro j
    obtain ⟨D,hD'⟩ := hD j
    refine ⟨D,fun i => ?_⟩
    by_cases he : i = j <;> simpa [x,y,he] using hD' i

end SEAC.Ax
