import SEAC.NoDirection

/-!
# The normal projection that keeps all additive coordinates
-/

noncomputable section
namespace SEAC.FiniteRank
open Cardinal Set Geo
open scoped Classical

variable {ι : Type} [Fintype ι] {K : Flag.Base} {x y : ι → ℂ}

def retained (x y : ι → ℂ) (v : ι → ℚ) : Set ℂ :=
  Flag.values x y (normalRows v) ∪ range x

theorem retained_lower (hf : Flag.Free K x y) (hs : Flag.Strict K x y) (v : ι → ℚ) :
    (Fintype.card ι : Cardinal) ≤ td K (retained x y v) := by
  have h := normalRows_rank v
  have he : Flag.dim K x y (normalRows v) ≤ td K (retained x y v) :=
    td_mono (Set.subset_union_left (s := Flag.values x y (normalRows v)) (t := range x))
  by_cases hfull : Fintype.card ι ≤ Flag.rank (normalRows v)
  · exact (Nat.cast_le.mpr hfull).trans ((hs.1 _ (Flag.sat_integral _)).trans he)
  by_cases hpos : 0 < Flag.rank (normalRows v)
  · have hb := hs.gap (normalRows v) hpos (lt_of_not_ge hfull)
    rw [← Nat.cast_add_one] at hb
    exact (Nat.cast_le.mpr h).trans (hb.trans he)
  have hn : Fintype.card ι = 1 := by omega
  obtain ⟨j⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card ι by omega)
  have hne : Pi.single j (1 : ℤ) ≠ (0 : ι → ℤ) := by
    intro heq
    simpa using congrFun heq j
  have hx : Transcendental K (x j) := by
    simpa only [Flag.rowAdd_single] using (hf _ hne).1
  rw [hn,Nat.cast_one,← td_single_one hx]
  exact td_mono (singleton_subset_iff.mpr (Or.inr (mem_range_self j)))

theorem retained_upper (hd : Flag.dim K x y ⊤ = Fintype.card ι) (v : ι → ℚ) :
    td K (retained x y v ∪ range y) ≤ Fintype.card ι := by
  rw [← hd]
  apply Flag.td_mono
  rintro _ ((h|⟨i,rfl⟩)|⟨i,rfl⟩)
  · exact (Set.union_subset_union
      (Set.image_mono (show (normalRows v : Set (Flag.Row ι)) ⊆ (⊤ : Flag.Lattice ι)
        from fun _ _ => Submodule.mem_top))
      (Set.image_mono (show (normalRows v : Set (Flag.Row ι)) ⊆ (⊤ : Flag.Lattice ι)
        from fun _ _ => Submodule.mem_top))) h
  · exact Or.inl ⟨_,Submodule.mem_top,Flag.rowAdd_single x i⟩
  · exact Or.inr ⟨_,Submodule.mem_top,Flag.rowMul_single y i⟩

theorem retained_alg (hf : Flag.Free K x y) (hs : Flag.Strict K x y)
    (hd : Flag.dim K x y ⊤ = Fintype.card ι) (v : ι → ℚ) (j : ι) :
    IsAlgebraic (extend K (retained x y v)) (y j) := by
  have h := retained_upper hd v
  rw [td_union] at h
  have he : td K (retained x y v) = Fintype.card ι :=
    (le_trans (self_le_add_right _ _) h).antisymm (retained_lower hf hs v)
  rw [he] at h
  have ht : td (extend K (retained x y v)) (range y) = 0 :=
    td_cancel natCast_lt_aleph0
      ((h.antisymm (self_le_add_right _ _)).trans (add_zero _).symm)
  exact td_zero_iff.mp ht _ (mem_range_self j)

end SEAC.FiniteRank
