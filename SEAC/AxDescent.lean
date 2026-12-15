import SEAC.AxUltraEval
import SEAC.BaseChange

/-!
# Descent from an internal affine relation to a single standard row

The field extension with unchanged transcendence degree creates no new
linear dependencies. Expanding in a fixed finite basis converts an
internal relation into finitely many equations on its coefficients.
-/

noncomputable section
namespace SEAC.Ax
open Set Filter EAC21.Arc IntermediateField
open scoped Classical

theorem expand_sum {K C E α β : Type} [Field K] [Field C] [Field E] [Algebra K C]
    [Algebra C E] [Algebra K E] [IsScalarTower K C E] [Fintype α] [Fintype β]
    {w : β → E} {v : α → E} {c : β → α → K} (hc : ∀ i, ∑ j, c i j • v j = w i)
    (b : β → C) :
    ∑ i, b i • w i = ∑ j, (∑ i, b i * algebraMap K C (c i j)) • v j := by
  simp only [Finset.sum_smul,mul_smul,IsScalarTower.algebraMap_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => by rw [← Finset.smul_sum,hc]

variable {I α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] {K : Flag.Base}
    [IsAlgClosed K] {u : Ultrafilter I}

theorem relation_descent (q : α → Up u ℂ)
    (h : deg K (range q) = deg (Up u K) (range q))
    (w : β → Up u ℂ) (hw : range w ⊆ adjoin K (range q))
    (a : β → I → K) (ha : ∑ i, pack u (a i) • w i = 0) :
    ∀ᶠ t in (u : Filter I), ∑ i, a i t • w i = 0 := by
  obtain ⟨s,hi,hm,_⟩ := span_columns (K := K) w
  choose c hc using hm
  let v (j : s) := w j
  have hi' : LinearIndependent (Up u K) v :=
    Geo.independent_of_equal_trdeg q h v (by rintro _ ⟨j,rfl⟩; exact hw ⟨j,rfl⟩) hi
  rw [expand_sum (v := v) hc (fun i => pack u (a i))] at ha
  have h0 := Fintype.linearIndependent_iff.mp hi' _ ha
  have he (j : s) : ∀ᶠ t in (u : Filter I), ∑ i, a i t * c i j = 0 := by
    apply pack_zero.mp
    rw [← pack_sum (u := u) (fun i t => a i t * c i j)]
    exact h0 j
  apply (eventually_all.mpr he).mono
  intro t ht
  rw [expand_sum (v := v) hc (fun i => a i t)]
  simp only [Algebra.algebraMap_self_apply,ht,zero_smul,Finset.sum_const_zero]

theorem no_varying_row {z y : I → ι → ℂ}
    (hf : AddFree K (vec u z))
    (h : deg K (range (vec u z) ∪ range (vec u y)) =
      deg (Up u K) (range (vec u z) ∪ range (vec u y)))
    (m : I → ι → ℤ) (hm : ∀ᶠ t in (u : Filter I),
      m t ≠ 0 ∧ Flag.rowAdd (z t) (m t) ∈ K) : False := by
  let q := Sum.elim (vec u z) (vec u y)
  have hq : range q = range (vec u z) ∪ range (vec u y) := by
    ext x
    constructor
    · rintro ⟨i|i,rfl⟩
      · exact .inl (mem_range_self i)
      · exact .inr (mem_range_self i)
    · rintro (⟨i,rfl⟩|⟨i,rfl⟩)
      · exact ⟨.inl i,rfl⟩
      · exact ⟨.inr i,rfl⟩
  rw [← hq] at h
  obtain ⟨c,hc⟩ := (up_constant u K (fun t => Flag.rowAdd (z t) (m t))).mpr
    (hm.mono fun _ ht => ht.2)
  obtain ⟨g,rfl⟩ := pack_surjective u c
  rw [← add_pack u K] at hc
  let w : Option ι → Up u ℂ := fun i => i.elim 1 (vec u z)
  let a : Option ι → I → K := fun i => i.elim (-g) (fun j t => (m t j : K))
  have hw : range w ⊆ adjoin K (range q) := by
    rintro _ ⟨i|i,rfl⟩
    · exact one_mem _
    · exact subset_adjoin K _ ⟨.inl i,rfl⟩
  have ha : ∑ i, pack u (a i) • w i = 0 := by
    rw [Fintype.sum_option]
    change pack u (-g) • (1 : Up u ℂ) + ∑ i, coeff u K m i • vec u z i = 0
    rw [map_neg,neg_smul,Algebra.smul_def,mul_one,hc,neg_add_cancel]
  obtain ⟨t,ht,hm'⟩ := ((relation_descent q h w hw a ha).and hm).exists
  apply hf (m t) hm'.1
  refine ⟨g t,?_⟩
  rw [Fintype.sum_option] at ht
  change -g t • (1 : Up u ℂ) + ∑ i, (m t i : K) • vec u z i = 0 at ht
  simp only [Algebra.smul_def,mul_one,map_intCast] at ht
  exact (neg_add_eq_zero.mp ht)

end SEAC.Ax
