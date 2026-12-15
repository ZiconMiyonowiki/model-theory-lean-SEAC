import SEAC.PositionBound

/-!
# Counting rational slopes and residual periods
-/

noncomputable section
namespace SEAC.Pos
open Filter
open scoped Classical

def rationals (N : ℕ) : Finset ℚ :=
  ((Finset.Icc (-(N : ℤ)) N) ×ˢ (Finset.range (N+1))).image
    (fun p => Rat.divInt p.1 p.2)

theorem rat_mem {N : ℕ} {q : ℚ} (hn : q.num.natAbs ≤ N) (hd : q.den ≤ N) :
    q ∈ rationals N := by
  refine Finset.mem_image.mpr ⟨(q.num,q.den),Finset.mem_product.mpr ⟨?_,?_⟩,q.num_divInt_den⟩
  · exact Finset.mem_Icc.mpr (by dsimp; omega)
  · exact Finset.mem_range.mpr (Nat.lt_succ_of_le hd)

theorem rat_card (N : ℕ) : (rationals N).card ≤ (2*N+1)*(N+1) := by
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product,Int.card_Icc,Finset.card_range]
  exact Nat.mul_le_mul_right _ (by omega)

theorem residue {N : ℕ} {r : ℚ} (hr : r.den ≤ N) :
    ∃ t ∈ rationals N, Complex.exp (r • Rel.tau) = Complex.exp (t • Rel.tau) := by
  let d := (r.den : ℤ)
  let m := r.num % d
  let k := r.num / d
  have hd : 0 < d := Int.natCast_pos.mpr r.den_pos
  have hm : 0 ≤ m := Int.emod_nonneg _ hd.ne'
  have hmd : m < d := Int.emod_lt_of_pos _ hd
  have hN : d ≤ N := Int.ofNat_le.mpr hr
  let t := Rat.divInt m d
  have ht : t ∈ rationals N :=
    Finset.mem_image.mpr ⟨(m,r.den),Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (by dsimp; omega),
      Finset.mem_range.mpr (Nat.lt_succ_of_le hr)⟩,rfl⟩
  have he : r = t + (k : ℚ) := by
    have hnum : (m : ℚ) + (d : ℚ) * (k : ℚ) = (r.num : ℚ) := by
      exact_mod_cast Int.emod_add_mul_ediv r.num d
    calc
      r = (r.num : ℚ) / (d : ℚ) := by
        rw [← Rat.divInt_eq_div]
        exact r.num_divInt_den.symm
      _ = _ := by
        unfold t
        rw [Rat.divInt_eq_div,← hnum,add_div,mul_div_cancel_left₀ _ (by exact_mod_cast hd.ne')]
  refine ⟨t,ht,?_⟩
  rw [he,add_smul,Int.cast_smul_eq_zsmul,Complex.exp_add,zsmul_eq_mul,
    Complex.exp_int_mul,Rel.exp_tau,one_zpow,mul_one]

def box (ι : Type) [Fintype ι] (N : ℕ) : Finset (ι → ℚ) :=
  Fintype.piFinset fun _ => rationals N

theorem box_mem {ι : Type} [Fintype ι] {q : ι → ℚ} {N : ℕ} (h : Func.HeightLE q N) :
    q ∈ box ι N :=
  Fintype.mem_piFinset.mpr fun i => rat_mem (h i).1 (h i).2

theorem rat_slow {g : ℕ → ℕ} (hg : Slow g) : Slow fun n => (rationals (g n)).card :=
  ((((Slow.const 2).mul hg).add (Slow.const 1)).mul (hg.add (Slow.const 1))).mono
    (Eventually.of_forall fun _ => rat_card _)

theorem box_slow (ι : Type) [Fintype ι] {g : ℕ → ℕ} (hg : Slow g) :
    Slow fun n => (box ι (g n)).card := by
  simpa [box] using (rat_slow hg).pow (Fintype.card ι)

end SEAC.Pos
