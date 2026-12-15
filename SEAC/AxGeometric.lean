import SEAC.AxLatticeAffine
import SEAC.AxUniform

/-!
# Uniform geometry of all large fibers defined over K

The open is chosen before the point and the matrix. The hypothesis
on the point is purely a transcendence degree bound.
-/

noncomputable section
namespace SEAC.Ax
open Set Cardinal SEAC.Flag MvPolynomial
open scoped Classical

variable {ι κ : Type} [Fintype ι] {K : Base} {X Y z y : ι → ℂ}

theorem uniform_geometric [IsAlgClosed K]
    (hy : ∀ i, Y i ≠ 0) (hf : Free K X Y)
    (hs : Strict K X Y) (hd : dim K X Y ⊤ = Fintype.card ι) :
    ∃ p : MvPolynomial (ι ⊕ ι) K, aeval (Sum.elim X Y) p ≠ 0 ∧
      ∀ z y : ι → ℂ, Satisfies K X Y z y → (∀ i, y i ≠ 0) →
        aeval (Sum.elim z y) p ≠ 0 →
        ∀ U : Flag.Lattice ι, 0 < Flag.rank U →
        (∀ m ∈ U, rowAdd z m ∈ K ∧ rowMul y m ∈ K) →
        ((Fintype.card ι - Flag.rank U : ℕ) : Cardinal) ≤ td K (range z ∪ range y) →
        (∀ i, y i ∈ K) ∧
        ∀ v : ι → ℂ, (∀ m ∈ U, rowAdd v m = 0) → Satisfies K X Y (z + v) y := by
  obtain ⟨p,hp,h⟩ := uniform_frame hy hf hs hd
  refine ⟨p,hp,fun z y hz hu hq U hr hm ht => ?_⟩
  have hc := h z y hz hu hq (lattice_frame hr hm ht)
  exact ⟨hc,lattice_affine hz (fun m e => (hm m e).1) hc ht⟩

theorem rows_in_span {m : κ → Row ι} (hy : ∀ i, y i ≠ 0)
    (hm : ∀ j, rowAdd z (m j) ∈ K ∧ rowMul y (m j) ∈ K) :
    ∀ u ∈ Submodule.span ℤ (range m), rowAdd z u ∈ K ∧ rowMul y u ∈ K := by
  intro u hu
  induction hu using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨j,rfl⟩ := hv
    exact hm j
  | zero => simp
  | add v w _ _ hv hw =>
    rw [rowAdd_add,rowMul_add hy]
    exact ⟨K.add_mem hv.1 hw.1,K.mul_mem hv.2 hw.2⟩
  | smul a v _ hv =>
    rw [rowAdd_smul,rowMul_smul]
    exact ⟨K.mul_mem (K.intCast_mem _) hv.1,K.pow_mem hv.2 _⟩

theorem kernel_in_span {m : κ → Row ι} {v : ι → ℂ} (hv : ∀ j, rowAdd v (m j) = 0) :
    ∀ u ∈ Submodule.span ℤ (range m), rowAdd v u = 0 := by
  intro u hu
  induction hu using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨j,rfl⟩ := hw
    exact hv j
  | zero => simp
  | add w w' _ _ hw hw' => rw [rowAdd_add,hw,hw',add_zero]
  | smul a w _ hw => rw [rowAdd_smul,hw,mul_zero]

theorem uniform_matrices [IsAlgClosed K]
    (hy : ∀ i, Y i ≠ 0) (hf : Free K X Y)
    (hs : Strict K X Y) (hd : dim K X Y ⊤ = Fintype.card ι) :
    ∃ p : MvPolynomial (ι ⊕ ι) K, aeval (Sum.elim X Y) p ≠ 0 ∧
      ∀ z y : ι → ℂ, Satisfies K X Y z y → (∀ i, y i ≠ 0) →
        aeval (Sum.elim z y) p ≠ 0 →
        ∀ {α : Type} [Fintype α] (m : α → Row ι), 0 < Fintype.card α →
        LinearIndependent ℤ m →
        (∀ j, rowAdd z (m j) ∈ K ∧ rowMul y (m j) ∈ K) →
        ((Fintype.card ι - Fintype.card α : ℕ) : Cardinal) ≤ td K (range z ∪ range y) →
        (∀ i, y i ∈ K) ∧
        ∀ v : ι → ℂ, (∀ j, rowAdd v (m j) = 0) → Satisfies K X Y (z + v) y := by
  obtain ⟨p,hp,h⟩ := uniform_geometric hy hf hs hd
  refine ⟨p,hp,?_⟩
  intro z y hz hu hq α inst m hr hi hm ht
  let U := Submodule.span ℤ (range m)
  have e : Flag.rank U = Fintype.card α := finrank_span_eq_card hi
  obtain ⟨hc,ha⟩ := h z y hz hu hq U (by rw [e]; exact hr)
    (rows_in_span hu hm) (by rw [e]; exact ht)
  exact ⟨hc,fun v hv => ha v (kernel_in_span hv)⟩

end SEAC.Ax
