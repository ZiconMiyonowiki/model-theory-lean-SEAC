import SEAC.FlagRows

/-!
# Integral row changes and their effect on synchronous coordinates
-/

noncomputable section
namespace SEAC.Flag
open Set Cardinal
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ]

variable {X Y : ι → ℂ}

abbrev Rows (κ ι : Type) := Row κ →ₗ[ℤ] Row ι

def projA (f : Rows κ ι) (X : ι → ℂ) (i : κ) := rowAdd X (f (Pi.single i 1))

def projM (f : Rows κ ι) (Y : ι → ℂ) (i : κ) := rowMul Y (f (Pi.single i 1))

omit [Fintype κ] in
theorem projM_ne (f : Rows κ ι) (hy : ∀ i, Y i ≠ 0) (i : κ) :
    projM f Y i ≠ 0 := rowMul_ne hy _

omit [Fintype ι] in
theorem decompose (f : Rows κ ι) (u : Row κ) :
    f u = ∑ i, u i • f (Pi.single i 1) := by
  have h : u = ∑ i, u i • (Pi.single i 1 : Row κ) := by
    calc
      _ = ∑ i, Pi.single i (u i) := (Finset.univ_sum_single u).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        ext j
        simp [Pi.single_apply]
  calc
    _ = f (∑ i, u i • (Pi.single i 1 : Row κ)) := congrArg f h
    _ = _ := by rw [map_sum]; simp only [map_smul]

omit [Fintype κ] in
theorem rowAdd_sum (X : ι → ℂ) (s : Finset κ) (g : κ → Row ι) :
    rowAdd X (∑ j ∈ s, g j) = ∑ j ∈ s, rowAdd X (g j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp only [Finset.sum_insert hi,rowAdd_add,ih]

omit [Fintype κ] in
theorem rowMul_sum (hy : ∀ i, Y i ≠ 0) (s : Finset κ) (g : κ → Row ι) :
    rowMul Y (∑ j ∈ s, g j) = ∏ j ∈ s, rowMul Y (g j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp only [Finset.sum_insert hi,Finset.prod_insert hi,rowMul_add hy,ih]

theorem rowAdd_proj (f : Rows κ ι) (X : ι → ℂ) (u : Row κ) :
    rowAdd (projA f X) u = rowAdd X (f u) := by
  rw [decompose f u,rowAdd_sum]
  simp only [rowAdd_smul]
  rfl

theorem rowMul_proj (f : Rows κ ι) (hy : ∀ i, Y i ≠ 0) (u : Row κ) :
    rowMul (projM f Y) u = rowMul Y (f u) := by
  rw [decompose f u,rowMul_sum hy]
  simp only [rowMul_smul]
  rfl

theorem values_map (f : Rows κ ι) (hy : ∀ i, Y i ≠ 0) (U : Lattice κ) :
    values X Y (U.map f) = values (projA f X) (projM f Y) U := by
  unfold values
  rw [Submodule.map_coe,Set.image_image,Set.image_image]
  simp_rw [← rowAdd_proj f X,← rowMul_proj f hy]

theorem values_range (f : Rows κ ι) (hy : ∀ i, Y i ≠ 0) :
    values X Y (LinearMap.range f) = values (projA f X) (projM f Y) ⊤ := by
  rw [← Submodule.map_top]
  exact values_map f hy ⊤

omit [Fintype κ] in
theorem projA_apply (f : Rows κ ι) (σ : ℂ ≃+* ℂ) (X : ι → ℂ) :
    projA f (σ ∘ X) = σ ∘ projA f X :=
  funext fun _ => rowAdd_map _ _ _

omit [Fintype κ] in
theorem projM_apply (f : Rows κ ι) (σ : ℂ ≃+* ℂ) (Y : ι → ℂ) :
    projM f (σ ∘ Y) = σ ∘ projM f Y :=
  funext fun _ => rowMul_map _ _ _

theorem realized_range (f : Rows κ ι) (hy : ∀ i, Y i ≠ 0)
    (h : ∀ i, projM f Y i = Complex.exp (projA f X i)) :
    Realized X Y (LinearMap.range f) := by
  rintro _ ⟨u,rfl⟩
  rw [← rowMul_proj f hy,← rowAdd_proj f X,
    show projM f Y = Complex.exp ∘ projA f X from funext h,row_exp]

end SEAC.Flag
