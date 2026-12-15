import SEAC.FlagResidual
import Mathlib.RingTheory.Localization.Module

/-!
# One extra row modulo the distinguished rational subspace
-/

noncomputable section
namespace SEAC.Flag
open Set Cardinal
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ]

variable {K : Base} {A : Submodule ℚ ℂ} {X Y : ι → ℂ}
variable {U V : Lattice ι} {g : Rows κ ι} {v : Row ι}

def fresh (U : Lattice ι) (v : Row ι) : Prop := ∀ m : ℤ, m • v ∈ U → m = 0

omit [Fintype ι] [Fintype κ] in
theorem Split.fresh {f : Rows κ ι} (s : Split U V f) {u : Row κ}
    (hu : u ≠ 0) : fresh U (f u) := by
  intro m hm
  have e := Submodule.disjoint_def.mp s.disj _ hm ⟨m • u,map_smul _ _ _⟩
  rw [← map_smul,← map_zero f] at e
  exact (smul_eq_zero.mp (s.inj e)).resolve_right hu

def put (t : ℂ) (z : κ → ℂ) : Option κ → ℂ
  | none => t
  | some i => z i

def combine (g : Rows κ ι) (v : Row ι) (m : Row (Option κ)) :=
  m none • v + g (m ∘ some)

omit [Fintype ι] [Fintype κ] in
theorem combine_zero (hv : fresh U v) (hi : Function.Injective g)
    (hg : LinearMap.range g = U) {m : Row (Option κ)} (h : combine g v m = 0) : m = 0 := by
  unfold combine at h
  have h0 : m none = 0 := hv _ (by
    rw [eq_neg_of_add_eq_zero_left h,← hg]
    exact (LinearMap.range g).neg_mem ⟨_,rfl⟩)
  rw [h0,zero_smul,zero_add,← map_zero g] at h
  have h' := hi h
  funext i
  cases i with
  | none => exact h0
  | some i => exact congrFun h' i

theorem rowAdd_put (X : ι → ℂ) (g : Rows κ ι) (v : Row ι) (m : Row (Option κ)) :
    rowAdd (put (rowAdd X v) (projA g X)) m = rowAdd X (combine g v m) := by
  rw [combine,rowAdd_add,rowAdd_smul,← rowAdd_proj]
  unfold rowAdd
  rw [Fintype.sum_option]
  rfl

theorem rowMul_put (hy : ∀ i, Y i ≠ 0) (g : Rows κ ι) (v : Row ι) (m : Row (Option κ)) :
    rowMul (put (rowMul Y v) (projM g Y)) m = rowMul Y (combine g v m) := by
  rw [combine,rowMul_add hy,rowMul_smul,← rowMul_proj g hy]
  unfold rowMul
  rw [Fintype.prod_option]
  rfl

theorem independent_mod {z : ι → ℂ} (h : ∀ m : Row ι, rowAdd z m ∈ A → m = 0) :
    LinearIndependent ℚ (A.mkQ ∘ z) := by
  apply (LinearIndependent.iff_fractionRing ℤ ℚ).mp
  rw [Fintype.linearIndependent_iff]
  intro m hm i
  have he : A.mkQ (rowAdd z m) = 0 := by
    unfold rowAdd
    simp only [← zsmul_eq_mul,map_sum,map_zsmul]
    exact hm
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at he
  exact congrFun (h _ he) i

omit [Fintype κ] in
theorem Realized.projection (h : Realized X Y U) (hg : LinearMap.range g = U) (i : κ) :
    Complex.exp (projA g X i) = projM g Y i :=
  (h _ (hg ▸ (show g (Pi.single i 1) ∈ LinearMap.range g from ⟨_,rfl⟩))).symm

theorem RelativeSC.independent (sc : RelativeSC K A) (hy : ∀ i, Y i ≠ 0)
    (hf : Free K X Y) (h : Realized X Y U) (hv : fresh U v)
    (hi : Function.Injective g) (hg : LinearMap.range g = U)
    {t : ℂ} (ht : t = rowAdd X v ∨ Complex.exp t = rowMul Y v) :
    LinearIndependent ℚ (A.mkQ ∘ put t (projA g X)) := by
  apply independent_mod
  intro m hm
  apply combine_zero hv hi hg
  by_contra hn
  obtain ⟨ha,he⟩ := sc.1 _ hm
  rcases ht with rfl | ht
  · rw [rowAdd_put] at ha
    exact (hf _ hn).1 (isAlgebraic_algebraMap (⟨_,ha⟩ : K))
  · have hq : Complex.exp ∘ put t (projA g X) = put (rowMul Y v) (projM g Y) := by
      funext j
      cases j with
      | none => exact ht
      | some i => exact h.projection hg i
    rw [← row_exp,hq,rowMul_put hy] at he
    exact (hf _ hn).2 (isAlgebraic_algebraMap (⟨_,he⟩ : K))

end SEAC.Flag
