import SEAC.FlagDefs

/-!
# Arithmetic of synchronous rows
-/

noncomputable section
namespace SEAC.Flag
open Set Cardinal
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ]

variable {X Y : ι → ℂ} {U V : Lattice ι}

@[simp] theorem rowAdd_zero (X : ι → ℂ) : rowAdd X 0 = 0 := by simp [rowAdd]

@[simp] theorem rowMul_zero (Y : ι → ℂ) : rowMul Y 0 = 1 := by simp [rowMul]

theorem rowAdd_add (X : ι → ℂ) (u v : Row ι) :
    rowAdd X (u+v) = rowAdd X u + rowAdd X v := by
  simp [rowAdd, add_mul, Finset.sum_add_distrib]

theorem rowMul_add (hy : ∀ i, Y i ≠ 0) (u v : Row ι) :
    rowMul Y (u+v) = rowMul Y u * rowMul Y v := by
  unfold rowMul
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => zpow_add₀ (hy i) _ _

theorem rowAdd_smul (X : ι → ℂ) (m : ℤ) (u : Row ι) :
    rowAdd X (m • u) = (m : ℂ) * rowAdd X u := by
  simp [rowAdd, Finset.mul_sum, mul_assoc]

theorem rowMul_smul (Y : ι → ℂ) (m : ℤ) (u : Row ι) :
    rowMul Y (m • u) = rowMul Y u ^ m := by
  unfold rowMul
  rw [← Finset.prod_zpow]
  apply Finset.prod_congr rfl
  intro i _
  rw [Pi.smul_apply,smul_eq_mul,mul_comm,zpow_mul]

theorem rowMul_ne (hy : ∀ i, Y i ≠ 0) (u : Row ι) :
    rowMul Y u ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hy i)

theorem rowAdd_single (X : ι → ℂ) (i : ι) :
    rowAdd X (Pi.single i 1) = X i := by
  unfold rowAdd
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [Pi.single_eq_of_ne h]
  · simp

theorem rowMul_single (Y : ι → ℂ) (i : ι) :
    rowMul Y (Pi.single i 1) = Y i := by
  unfold rowMul
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ h
    simp [Pi.single_eq_of_ne h]
  · simp

theorem rowAdd_map (σ : ℂ ≃+* ℂ) (X : ι → ℂ) (u : Row ι) :
    rowAdd (σ ∘ X) u = σ (rowAdd X u) := by
  simp [rowAdd]

theorem rowMul_map (σ : ℂ ≃+* ℂ) (Y : ι → ℂ) (u : Row ι) :
    rowMul (σ ∘ Y) u = σ (rowMul Y u) := by
  simp [rowMul,map_zpow₀]

theorem row_exp (X : ι → ℂ) (u : Row ι) :
    rowMul (Complex.exp ∘ X) u = Complex.exp (rowAdd X u) := by
  simp [rowMul,rowAdd,Complex.exp_sum,Complex.exp_int_mul]

def Realized (X Y : ι → ℂ) (U : Lattice ι) : Prop :=
  ∀ u ∈ U, rowMul Y u = Complex.exp (rowAdd X u)

theorem Realized.sup (hy : ∀ i, Y i ≠ 0)
    (h : Realized X Y U) (h' : Realized X Y V) : Realized X Y (U ⊔ V) := by
  intro u hu
  obtain ⟨x,hx,y,hy',rfl⟩ := Submodule.mem_sup.mp hu
  rw [rowMul_add hy,h _ hx,h' _ hy',rowAdd_add,Complex.exp_add]

theorem Realized.point (h : Realized X Y ⊤) (i : ι) :
    Y i = Complex.exp (X i) := by
  simpa only [rowMul_single,rowAdd_single] using h (Pi.single i 1) (Submodule.mem_top)

end SEAC.Flag
