import SEAC.AffineTable
import SEAC.FiberOpen
import SEAC.FuncPosition

/-!
# From integral row identities to equations on an entire affine plane
-/

noncomputable section
namespace SEAC.Pos
open Set MvPolynomial

variable {ι η : Type} [Fintype ι] [Fintype η] {A : Submodule ℚ ℂ}
  {a : η → ℂ} {z : ι → ℂ} {s : Finset ι}
  {q : ι → s ⊕ η → ℚ} {r : ι → ℚ}

def direction (q : ι → s ⊕ η → ℚ) (j : s) : ι → ℚ :=
  fun i => q i (.inl j)

omit [Fintype ι] in
theorem Table.dir_ne (h : Table A a z s q r) (ha : Parameters A a) (j : s) :
    direction q j ≠ 0 := by
  intro he
  have hh : q j (.inl j) = 0 := congrFun he j
  exact one_ne_zero ((h.pivot ha j).symm.trans hh)

theorem Table.orthogonal (h : Table A a z s q r) (ha : Parameters A a)
    (m : ι → ℤ) (hm : Flag.rowAdd z m ∈ A) (j : s) :
    (∑ i, (m i : ℚ) * direction q j i) = 0 := by
  have he : A.mkQ (Rel.row m z) = 0 := by
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,Rel.row_eq]
    exact hm
  rw [Rel.mkQ_row] at he
  rw [show A.mkQ ∘ z = fun i => ∑ j : s, q i (.inl j) • A.mkQ (z j) from
    funext (h.project ha)] at he
  simp only [← Int.cast_smul_eq_zsmul ℚ,
    Finset.smul_sum,smul_smul] at he
  rw [Finset.sum_comm] at he
  simp_rw [← Finset.sum_smul] at he
  exact Fintype.linearIndependent_iff.mp h.ind
    (fun j => ∑ i, (m i : ℚ) * direction q j i) he j

theorem Table.orthogonal_cast (h : Table A a z s q r) (ha : Parameters A a) (j : s)
    (m : ι → ℤ) (hm : Flag.rowAdd z m ∈ A) :
    Flag.rowAdd (fun i => (direction q j i : ℂ)) m = 0 := by
  unfold Flag.rowAdd
  simpa using congrArg (fun u : ℚ => (u : ℂ)) (h.orthogonal ha m hm j)

theorem Table.orthogonal_shift (h : Table A a z s q r) (ha : Parameters A a)
    (u : s → ℂ) (m : ι → ℤ) (hm : Flag.rowAdd z m ∈ A) :
    Flag.rowAdd (Func.affinePosition a Rel.tau (pack q r) u - z) m = 0 := by
  have ht (i : ι) : (Func.affinePosition a Rel.tau (pack q r) u - z) i =
      ∑ j, (u j - z j) * (direction q j i : ℂ) := by
    rw [Pi.sub_apply]
    conv_lhs => rhs; rw [← h.position]
    simp only [Func.affinePosition,add_sub_add_right_eq_sub,← Finset.sum_sub_distrib,sub_mul]
    rfl
  unfold Flag.rowAdd
  simp only [ht,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  have he := h.orthogonal_cast ha j m hm
  rw [Flag.rowAdd] at he
  simp_rw [mul_left_comm _ (u j - z j),← Finset.mul_sum,he,mul_zero]

end SEAC.Pos
