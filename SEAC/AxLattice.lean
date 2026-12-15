import SEAC.AxFrame
import SEAC.FlagMoveRows
import SEAC.FlagSaturation

/-!
# A frame from an arbitrary integral lattice and a degree lower bound

No exponential equation or predimension hypothesis enters here.
-/

noncomputable section
namespace SEAC.Ax
open Set Cardinal Submodule EAC21.Arc SEAC.Flag
open scoped Classical

variable {ι : Type} [Fintype ι] {K : Base} {z y : ι → ℂ} {U : Flag.Lattice ι}

def Pivots (U : Flag.Lattice ι) (s : Finset ι) : Prop :=
  s.card + Flag.rank U = Fintype.card ι ∧
  (∀ j : ↥(sᶜ), ∃ m ∈ U, m j ≠ 0 ∧ (∀ k : ↥(sᶜ), j ≠ k → m k = 0)) ∧
  ∀ i : ι, ∃ c : s → ℚ, Pi.single i (1 : ℚ) -
    ∑ j : s, c j • Pi.single j.val (1 : ℚ) ∈ rational U

theorem find_pivots (U : Flag.Lattice ι) : ∃ s, Pivots U s := by
  let Q := rational U
  let w (i : ι) := Q.mkQ (Pi.single i (1 : ℚ))
  have he (c : ι → ℚ) : Q.mkQ c = ∑ i, c i • w i := by
    simp only [w,← map_smul,← map_sum]
    apply congrArg Q.mkQ
    funext j
    rw [Finset.sum_apply,Finset.sum_eq_single j]
    · simp
    · intro i _ h
      simp [Pi.single_eq_of_ne (Ne.symm h)]
    · simp
  have ht : span ℚ (range w) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨c,rfl⟩ := Q.mkQ_surjective x
    rw [he]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (subset_span (mem_range_self i))
  obtain ⟨s,_,hm,hc⟩ := select_columns (M := ℚ) w
  refine ⟨s,?_,?_,?_⟩
  · rw [hc,ht,finrank_top,← rank_rational]
    exact Q.finrank_quotient_add_finrank.trans (Module.finrank_pi ℚ)
  · intro j
    obtain ⟨c,hj,h0,h⟩ := pivot_relation w s hm j
    have hu : c ∈ Q := (Submodule.Quotient.mk_eq_zero _).mp ((he c).trans h)
    obtain ⟨d,hd,m,hmu,hm⟩ := rational_denominator hu
    have e (i : ι) : (m i : ℚ) = d * c i := by
      change ratRow m i = _
      rw [← hm,Pi.smul_apply,zsmul_eq_mul]
    refine ⟨m,hmu,?_,?_⟩
    · have hn : (m j : ℚ) ≠ 0 := by rw [e]; exact mul_ne_zero (by exact_mod_cast hd) hj
      exact_mod_cast hn
    · intro k hk
      have hz : (m k : ℚ) = 0 := by rw [e,h0 k hk,mul_zero]
      exact_mod_cast hz
  · intro i
    have hi := hm i
    rw [image_eq_range] at hi
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hi
    refine ⟨c,(Submodule.Quotient.mk_eq_zero _).mp ?_⟩
    change Q.mkQ _ = 0
    simp only [map_sub,map_sum,map_smul]
    exact sub_eq_zero.mpr hc.symm

theorem lattice_frame
    (hu : 0 < Flag.rank U) (hr : ∀ m ∈ U, rowAdd z m ∈ K ∧ rowMul y m ∈ K)
    (hd : ((Fintype.card ι - Flag.rank U : ℕ) : Cardinal) ≤ td K (range z ∪ range y)) :
    ∃ s t, Frame K s t z y := by
  obtain ⟨s,hs,hp,_⟩ := find_pivots U
  obtain ⟨t,ht,hD⟩ := find_coordinates K (Sum.elim z y)
  rw [Flag.range_sum] at ht
  refine ⟨s,t,by omega,?_,?_,?_⟩
  · have h : Fintype.card ι - Flag.rank U ≤ t.card := by exact_mod_cast hd.trans ht
    omega
  · intro j
    obtain ⟨m,hm,hj,h0⟩ := hp j
    exact ⟨m,hj,h0,hr m hm⟩
  · intro j
    obtain ⟨D,hD'⟩ := hD j
    refine ⟨D,fun i => ?_⟩
    by_cases e : i = j <;> simpa [e] using hD' i

end SEAC.Ax
