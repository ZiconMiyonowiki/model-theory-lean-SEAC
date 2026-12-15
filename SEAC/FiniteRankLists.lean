import SEAC.FiniteRankSize

/-!
# Finite lists of possible multiplicative coordinates
-/

noncomputable section
namespace SEAC.FiniteRank
open scoped Classical

def Polylog (f : ℕ → ℕ) : Prop :=
  ∃ c e : ℕ, ∀ R, f R ≤ c * (1 + logSize R) ^ e

theorem Polylog.slow {f : ℕ → ℕ} (h : Polylog f) : Slow f := by
  obtain ⟨c,e,h⟩ := h
  exact ((Slow.const c).mul (((Slow.const 1).add logSize_slow).pow e)).mono
    (Filter.Eventually.of_forall h)

theorem Polylog.pow {f : ℕ → ℕ} (h : Polylog f) (m : ℕ) : Polylog (fun R => f R ^ m) := by
  obtain ⟨c,e,h⟩ := h
  refine ⟨c^m,e*m,fun R => ?_⟩
  rw [pow_mul,← mul_pow]
  exact Nat.pow_le_pow_left (h R) _

theorem Polylog.mul_const {f : ℕ → ℕ} (h : Polylog f) (m : ℕ) :
    Polylog (fun R => f R * m) := by
  obtain ⟨c,e,h⟩ := h
  refine ⟨m*c,e,fun R => ?_⟩
  dsimp only
  rw [mul_assoc,mul_comm (f R)]
  exact Nat.mul_le_mul_left m (h R)

theorem Polylog.mono {f g : ℕ → ℕ} (h : Polylog f) (ht : ∀ R, g R ≤ f R) : Polylog g := by
  obtain ⟨c,e,h⟩ := h
  exact ⟨c,e,fun R => (ht R).trans (h R)⟩

variable {ι η J : Type} [Fintype ι] [Fintype η] [Fintype J]

def integerBox (η : Type) [Fintype η] (T : ℕ) : Finset (η → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(T : ℤ)) T

theorem integerBox_mem {v : η → ℤ} {T : ℕ} (h : ∀ j, ‖v j‖ ≤ (T : ℝ)) :
    v ∈ integerBox η T := by
  refine Fintype.mem_piFinset.mpr (fun j => Finset.mem_Icc.mpr ?_)
  have hj := h j
  rw [Int.norm_eq_abs] at hj
  exact abs_le.mp (by exact_mod_cast hj : |v j| ≤ (T : ℤ))

theorem integerBox_count (η : Type) [Fintype η] (B : ℕ) :
    Polylog (fun R => (integerBox η (B*(1+logSize R))).card) := by
  have h : Polylog (fun R => (Finset.Icc (-(↑(B*(1+logSize R)) : ℤ)) ↑(B*(1+logSize R))).card) := by
    refine ⟨2*B+1,1,fun R => ?_⟩
    dsimp only
    rw [Int.card_Icc,pow_one,add_mul,one_mul,mul_assoc]
    omega
  simpa only [integerBox,Fintype.card_piFinset,Finset.prod_const,Finset.card_univ] using
    h.pow (Fintype.card η)

theorem residue {N : ℕ} (hN : 0 < N) (m : ℤ) :
    ∃ t ∈ Finset.range N, Complex.exp (((m : ℚ) / N) • Rel.tau) =
      Complex.exp (((t : ℚ) / N) • Rel.tau) := by
  let r := m % (N : ℤ)
  let k := m / (N : ℤ)
  have hn : 0 < (N : ℤ) := by exact_mod_cast hN
  have hr : 0 ≤ r := Int.emod_nonneg _ hn.ne'
  have hr' : r < (N : ℤ) := Int.emod_lt_of_pos _ hn
  refine ⟨r.toNat,Finset.mem_range.mpr (by omega),?_⟩
  have he : (m : ℚ) / N = (r.toNat : ℚ) / N + k := by
    have hh : (r.toNat : ℤ) + N * k = m := by
      rw [Int.toNat_of_nonneg hr]
      exact Int.emod_add_mul_ediv m N
    have hh' : (r.toNat : ℚ) + N * (k : ℚ) = m := by exact_mod_cast hh
    rw [← hh',add_div,mul_div_cancel_left₀ _ (by exact_mod_cast hN.ne')]
  rw [he,add_smul,Int.cast_smul_eq_zsmul,Complex.exp_add,zsmul_eq_mul,
    Complex.exp_int_mul,Rel.exp_tau,one_zpow,mul_one]

def options (a : η → ℂ) (N T : ℕ) : Finset ℂ :=
  ((integerBox η T) ×ˢ (Finset.range N)).image fun p =>
    Complex.exp (Pos.dot a (fun j => (p.1 j : ℚ) / N) + ((p.2 : ℚ) / N) • Rel.tau)

theorem options_count (a : η → ℂ) (N B : ℕ) :
    Polylog (fun R => (options a N (B*(1+logSize R))).card) := by
  apply ((integerBox_count η B).mul_const (Finset.range N).card).mono
  intro R
  exact Finset.card_image_le.trans_eq (Finset.card_product _ _)

omit [Fintype ι] in
theorem options_mem (a : η → ℂ) {N T : ℕ} (hN : 0 < N)
    (n : Index ι η → ℤ) (i : ι) (h : ∀ j, ‖n (i,.inl j)‖ ≤ (T : ℝ)) :
    Complex.exp (point a (reduced N n) i) ∈ options a N T := by
  obtain ⟨t,ht,he⟩ := residue hN (n (i,.inr ()))
  refine Finset.mem_image.mpr ⟨(fun j => n (i,.inl j),t),
    Finset.mem_product.mpr ⟨integerBox_mem h,ht⟩,?_⟩
  simp only [point,split_phase,Complex.exp_add,reduced,Function.comp_def,he]

theorem multiplicative_lists [Nonempty ι] {A : Submodule ℚ ℂ} {b : J → Block ι}
    (g : Gunaydin) (l : LaurentII) (hA : GoodSpace A) (hb : Separates (differences b)) :
    ∃ S : ℕ → Finset (ι → ℂ), Polylog (fun R => (S R).card) ∧
      ∀ (R : ℕ) (z : ι → ℂ), (∀ j, (b j).valid z) →
        (∀ i, z i ∈ A) → ‖z‖ ≤ R → Complex.exp ∘ z ∈ S R := by
  obtain ⟨η,inst,a,ha⟩ := Pos.parameters hA
  obtain ⟨N,B,hN,h⟩ := coordinate_bound g l ha hb
  refine ⟨fun R => Fintype.piFinset (fun _ => options a N (B*(1+logSize R))),
    ?_,fun R z hz hzA hR => ?_⟩
  · simpa using (options_count a N B).pow (Fintype.card ι)
  · obtain ⟨n,rfl,hn⟩ := h R z hz hzA hR
    exact Fintype.mem_piFinset.mpr fun i => options_mem a hN n i (hn i)

end SEAC.FiniteRank
