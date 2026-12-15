import SEAC.Func

/-!
# Transporting a multiplicative relation along an integral basis
-/

noncomputable section
namespace SEAC.Pos
open Func

variable {ι κ : Type} [Fintype ι] [Fintype κ]

def combine (m : κ → ι → ℤ) (c : κ → ℤ) : ι → ℤ := ∑ j, c j • m j

omit [Fintype ι] in
theorem combine_ne {m : κ → ι → ℤ} (hi : LinearIndependent ℤ m)
    {c : κ → ℤ} (hc : c ≠ 0) : combine m c ≠ 0 :=
  fun h => hc (funext (Fintype.linearIndependent_iff.mp hi c h))

theorem combine_mon {y : ι → ℂ} (hy : ∀ i, y i ≠ 0) (m : κ → ι → ℤ) (c : κ → ℤ) :
    mon y (combine m c) = mon (fun j => mon y (m j)) c := by
  classical
  unfold combine
  change mon y (∑ j, c j • m j) = ∏ j, mon y (m j) ^ c j
  induction Finset.univ (α := κ) using Finset.induction with
  | empty => simp [mon]
  | @insert i s h ih =>
    rw [Finset.sum_insert h,Finset.prod_insert h,mon_add hy,mon_smul,ih]

def factor (m : κ → ι → ℤ) : ℕ :=
  Fintype.card κ * Finset.univ.sup (fun j => Finset.univ.sup (fun i => (m j i).natAbs))

theorem combine_bound (m : κ → ι → ℤ) {c : κ → ℤ} {n : ℕ}
    (hc : ∀ j, (c j).natAbs ≤ n) (i : ι) :
    (combine m c i).natAbs ≤ factor m * n := by
  let N := Finset.univ.sup (fun j => Finset.univ.sup (fun i => (m j i).natAbs))
  have hu (j : κ) : (m j i).natAbs ≤ N :=
    le_trans (Finset.le_sup (f := fun i => (m j i).natAbs) (Finset.mem_univ i))
      (Finset.le_sup (f := fun j => Finset.univ.sup fun i => (m j i).natAbs) (Finset.mem_univ j))
  simp only [combine, Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [← Int.ofNat_le,Int.natCast_natAbs]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  calc
    _ ≤ ∑ _j : κ, (N : ℤ) * n := Finset.sum_le_sum fun j _ => by
      rw [abs_mul,mul_comm]
      exact mul_le_mul (by rw [← Int.natCast_natAbs]; exact Int.ofNat_le.mpr (hu j))
        (by rw [← Int.natCast_natAbs]; exact Int.ofNat_le.mpr (hc j))
        (abs_nonneg _) (Int.natCast_nonneg _)
    _ = _ := by simp [factor,N,mul_assoc]

theorem has_basis_relation {y : ι → ℂ} (hy : ∀ i, y i ≠ 0)
    (B : Finset (ι → ℤ)) (hB : ∀ m, IsAlgebraic ℚ (mon y m) ↔
      m ∈ Submodule.span ℤ (B : Set (ι → ℤ)))
    (hr : ∃ m, m ≠ 0 ∧ mon y m = 1) :
    ∃ c : B → ℤ, c ≠ 0 ∧ mon (fun j : B => mon y j.val) c = 1 := by
  obtain ⟨m,hm,he⟩ := hr
  have hmem := (hB m).mp (by rw [he]; exact isAlgebraic_one)
  rw [← Subtype.range_val (s := (B : Set (ι → ℤ)))] at hmem
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hmem
  refine ⟨c,fun hz => hm ?_,?_⟩
  · rw [← hc,hz]
    simp
  · rw [← combine_mon hy (Subtype.val : B → ι → ℤ)]
    exact (congrArg (mon y) hc).trans he

end SEAC.Pos
