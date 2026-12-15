import SEAC.AxTangent
import SEAC.AxPivot
import EAC21.ArcCharacter

/-!
# Logarithmic rows with constant coefficients
-/

noncomputable section
namespace SEAC.Ax
open Set Cardinal Module Submodule
open EAC21.Arc
open scoped Classical

variable {C E β ι : Type} [Field C] [Field E] [Algebra C E]
    {D : β → Derivation C E E}

def dlog (C : Type) [Field C] [Algebra C E] (y : E) : Form C E := y⁻¹ • coord C y

theorem dlog_apply (y : E) (δ : Derivation C E E) : dlog C y δ = δ y / y := by
  simp [dlog,coord,inv_mul_eq_div]

theorem dlog_comm {y : E} (hy : y ≠ 0) (d δ : Derivation C E E) :
    d (dlog C y δ) = dlog C y ⁅d,δ⁆ + δ (dlog C y d) := by
  simp only [dlog_apply,Derivation.commutator_apply,Derivation.leibniz_div,smul_eq_mul]
  field_simp
  ring

variable [Fintype ι] {x y : ι → E}

def logMap (C : Type) [Field C] [Algebra C E] (y : ι → E) :
    (ι → C) →ₗ[C] Form C E := lin C (dlog C ∘ y)

def addMap (D : β → Derivation C E E) (x : ι → E) :
    (ι → C) →ₗ[C] (β → E) := lin C (fun i b => D b (x i))

theorem logMap_apply (c : ι → C) (y : ι → E) (δ : Derivation C E E) :
    logMap C y c δ = ∑ i, c i • dlog C (y i) δ := by
  change (∑ i, c i • dlog C (y i)) δ = _
  rw [Finset.sum_apply]
  rfl

theorem addMap_apply (D : β → Derivation C E E) (c : ι → C) (x : ι → E) (b : β) :
    addMap D x c b = ∑ i, c i • D b (x i) := by
  change (∑ i, c i • (fun a => D a (x i))) b = _
  rw [Finset.sum_apply]
  rfl

theorem logMap_comm (hy : ∀ i, y i ≠ 0) (c : ι → C) (d δ : Derivation C E E)
    (h : logMap C y c d = 0) :
    d (logMap C y c δ) = logMap C y c ⁅d,δ⁆ := by
  have he := congrArg δ h
  rw [logMap_apply,map_sum,map_zero] at he
  simp only [Derivation.map_smul] at he
  rw [logMap_apply,map_sum,logMap_apply]
  simp only [Derivation.map_smul,dlog_comm (hy _) d δ,smul_add,Finset.sum_add_distrib,he,add_zero]

theorem logMap_char (hy : ∀ i, y i ≠ 0) (m : ι → ℤ) (δ : Derivation C E E) :
    logMap C y (zrow C m) δ = δ (charEval y m) / charEval y m := by
  rw [logMap_apply,log_character δ y hy]
  simp only [zrow,dlog_apply,Algebra.smul_def,map_intCast,dot]

theorem addMap_dot (D : β → Derivation C E E) (x : ι → E) (m : ι → ℤ) (b : β) :
    addMap D x (zrow C m) b = D b (dot x m) := by
  rw [addMap_apply,deriv_dot]
  simp only [zrow,Algebra.smul_def,map_intCast,dot]

theorem logMap_mem (C : Type) [Field C] [Algebra C E] {S : Set E}
    (hy : ∀ i, y i ∈ S) (c : ι → C) :
    logMap C y c ∈ span E (coord C '' S) := by
  let P := span E (coord C '' S)
  change ∑ i, c i • dlog C (y i) ∈ P
  apply P.sum_mem
  intro i _
  rw [← IsScalarTower.algebraMap_smul E]
  exact P.smul_mem _ (P.smul_mem _ (subset_span ⟨_,hy i,rfl⟩))

theorem log_kernel_lt (hD : CommonConstants D) (hy : ∀ i, y i ≠ 0)
    (hn : ¬ ∀ i, ∃ c : C, algebraMap C E c = y i) :
    finrank C (LinearMap.ker (logMap C y)) < Fintype.card ι := by
  rw [← Module.finrank_pi C]
  apply Submodule.finrank_lt
  intro h
  apply hn
  intro i
  apply hD
  intro b
  have e : logMap C y (Pi.single i 1) = 0 := LinearMap.mem_ker.mp (by rw [h]; exact mem_top)
  rw [logMap,lin_single] at e
  have he : dlog C (y i) (D b) = 0 := congrFun e (D b)
  rw [dlog_apply] at he
  exact (div_eq_zero_iff.mp he).resolve_right (hy i)

end SEAC.Ax
