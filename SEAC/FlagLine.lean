import SEAC.FlagResidual

/-!
# A rank-one obstruction to freeness in a strict block
-/

noncomputable section
namespace SEAC.Flag
open Set Cardinal IntermediateField
open scoped Classical

variable {ι : Type}

def line (u : Row ι) : Lattice ι where
  carrier := {v | ∃ m : ℤ, m ≠ 0 ∧ ∃ k : ℤ, m • v = k • u}
  zero_mem' := ⟨1,one_ne_zero,0,by simp⟩
  add_mem' := by
    rintro v w ⟨m,hm,k,hk⟩ ⟨n,hn,l,hl⟩
    refine ⟨m*n,mul_ne_zero hm hn,n*k+m*l,?_⟩
    rw [smul_add,add_smul,mul_smul n k,mul_smul m l,← hk,← hl,
      ← mul_smul,← mul_smul,mul_comm n m]
  smul_mem' := by
    rintro k v ⟨m,hm,n,e⟩
    exact ⟨m,hm,k*n,by rw [smul_comm,e,mul_smul]⟩

theorem line_self (u : Row ι) : u ∈ line u := ⟨1,one_ne_zero,1,rfl⟩

theorem sat_line (u : Row ι) : Saturated (line u) := by
  rintro m hm v ⟨n,hn,k,hk⟩
  exact ⟨n*m,mul_ne_zero hn hm,k,by rw [mul_smul,hk]⟩

theorem alg_zpow {F : Type} [Field F] [Algebra F ℂ] {x : ℂ} {m : ℤ}
    (hm : m ≠ 0) (h : IsAlgebraic F (x^m)) : IsAlgebraic F x := by
  apply IsAlgebraic.of_pow (Int.natAbs_pos.mpr hm)
  rw [← zpow_natCast,Int.natCast_natAbs]
  rcases le_total 0 m with h'|h'
  · rwa [abs_of_nonneg h']
  · rw [abs_of_nonpos h',zpow_neg]
    exact h.inv

variable [Fintype ι] {X Y : ι → ℂ} {u v : Row ι}

theorem line_add {F : Type} [Field F] [Algebra F ℂ] (h : v ∈ line u)
    (ha : IsAlgebraic F (rowAdd X u)) : IsAlgebraic F (rowAdd X v) := by
  obtain ⟨m,hm,k,e⟩ := h
  let L := algebraicClosure F ℂ
  have hx : rowAdd X u ∈ L := mem_algebraicClosure_iff.mpr ha
  have he := congrArg (rowAdd X) e
  rw [rowAdd_smul,rowAdd_smul] at he
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have he' : rowAdd X v = k * rowAdd X u / m :=
    (eq_div_iff hm').mpr (by rw [mul_comm]; exact he)
  rw [he']
  exact mem_algebraicClosure_iff.mp (L.div_mem (L.mul_mem (L.intCast_mem k) hx)
    (L.intCast_mem m))

theorem line_mul {F : Type} [Field F] [Algebra F ℂ] (h : v ∈ line u)
    (ha : IsAlgebraic F (rowMul Y u)) : IsAlgebraic F (rowMul Y v) := by
  obtain ⟨m,hm,k,e⟩ := h
  apply alg_zpow hm
  rw [← rowMul_smul,e,rowMul_smul]
  exact mem_algebraicClosure_iff.mp ((algebraicClosure F ℂ).pow_mem
    (mem_algebraicClosure_iff.mpr ha) k)

variable {K : Base}

theorem alg_mem {F : Type} [Field F] [Algebra F ℂ] {L : IntermediateField F ℂ} {x : ℂ}
    (hx : x ∈ L) : IsAlgebraic L x := isAlgebraic_algebraMap (⟨x,hx⟩ : L)

theorem dim_line_le {T : Set ℂ}
    (hX : IsAlgebraic (adjoin K T) (rowAdd X u))
    (hY : IsAlgebraic (adjoin K T) (rowMul Y u)) :
    dim K X Y (line u) ≤ td K T := by
  apply td_le_alg
  rintro _ (⟨v,hv,rfl⟩|⟨v,hv,rfl⟩)
  · exact line_add hv hX
  · exact line_mul hv hY

theorem Strict.one_free (hs : Strict K X Y) {u : Row ι} (hu : u ≠ 0)
    (hn : 1 < Fintype.card ι) : 1 < dim K X Y (line u) := by
  by_contra! h
  have h0 : 0 < rank (line u) := rank_pos fun he => by
    have hx := line_self u
    rw [he] at hx
    exact hu hx
  have h1 : 1 ≤ (rank (line u) : Cardinal) := by exact_mod_cast h0
  have hr := hs.1 _ (sat_line u)
  have h2 : rank (line u) ≤ 1 := by exact_mod_cast hr.trans h
  exact hs.2 ⟨_,⟨sat_line u,le_antisymm (h.trans h1) hr⟩,h0,h2.trans_lt hn⟩

theorem Strict.free (hs : Strict K X Y) (hn : 1 < Fintype.card ι) : Free K X Y := by
  intro u hu
  have h := (hs.one_free hu hn).not_ge
  constructor
  · intro hx
    exact h ((dim_line_le (hx.tower_top (adjoin K {rowMul Y u}))
      (alg_mem (subset_adjoin K {rowMul Y u} (mem_singleton _)))).trans (td_singleton K _))
  · intro hy
    exact h ((dim_line_le (alg_mem (subset_adjoin K {rowAdd X u} (mem_singleton _)))
      (hy.tower_top (adjoin K {rowAdd X u}))).trans (td_singleton K _))

end SEAC.Flag
