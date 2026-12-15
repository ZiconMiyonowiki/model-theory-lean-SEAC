import SEAC.Flag
import SEAC.Fibers

/-!
# Synchronous projection perpendicular to a rational direction

In a free strict tuple of total transcendence degree n, keeping every
multiplicative coordinate and the additive combinations perpendicular
to any rational direction retains transcendence degree n.
-/

noncomputable section
namespace SEAC.Geo
open Cardinal Set

variable {ι : Type} [Fintype ι] {K : Base ℂ} {x y : ι → ℂ}

def pairing (v : ι → ℚ) : (ι → ℚ) →ₗ[ℚ] ℚ where
  toFun u := ∑ i, u i * v i
  map_add' u t := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c u := by simp [Finset.mul_sum,mul_assoc]

def normalRows (v : ι → ℚ) : Flag.Lattice ι :=
  Flag.integral (LinearMap.ker (pairing v))

theorem mem_normalRows (v : ι → ℚ) (m : Flag.Row ι) :
    m ∈ normalRows v ↔ (∑ i, (m i : ℚ) * v i) = 0 := Iff.rfl

theorem normalRows_rank (v : ι → ℚ) :
    Fintype.card ι ≤ Flag.rank (normalRows v) + 1 := by
  rw [normalRows,Flag.rank_integral]
  have hr := (pairing v).finrank_range_add_finrank_ker
  have hu := (LinearMap.range (pairing v)).finrank_le
  rw [Module.finrank_self] at hu
  rw [Module.finrank_pi] at hr
  omega

def normalValues (x y : ι → ℂ) (v : ι → ℚ) : Set ℂ :=
  Flag.values x y (normalRows v) ∪ range y

theorem normal_lower (hf : Flag.Free K x y) (hs : Flag.Strict K x y) (v : ι → ℚ) :
    (Fintype.card ι : Cardinal) ≤ td K (normalValues x y v) := by
  have h := normalRows_rank v
  have he : Flag.dim K x y (normalRows v) ≤ td K (normalValues x y v) :=
    td_mono (Set.subset_union_left (s := Flag.values x y (normalRows v)) (t := range y))
  by_cases hfull : Fintype.card ι ≤ Flag.rank (normalRows v)
  · exact (Nat.cast_le.mpr hfull).trans ((hs.1 _ (Flag.sat_integral _)).trans he)
  by_cases hpos : 0 < Flag.rank (normalRows v)
  · have hb := hs.gap (normalRows v) hpos (lt_of_not_ge hfull)
    rw [← Nat.cast_add_one] at hb
    exact (Nat.cast_le.mpr h).trans (hb.trans he)
  have hn : Fintype.card ι = 1 := by omega
  obtain ⟨j⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card ι by omega)
  rw [hn,Nat.cast_one,← td_single_one (free_mul_transcendental hf j)]
  exact td_mono (singleton_subset_iff.mpr (Or.inr (mem_range_self j)))

theorem normal_upper (hd : Flag.dim K x y ⊤ = Fintype.card ι) (v : ι → ℚ) :
    td K (normalValues x y v ∪ range x) ≤ Fintype.card ι := by
  rw [← hd]
  apply Flag.td_mono
  rintro _ ((h|⟨i,rfl⟩)|⟨i,rfl⟩)
  · exact (Set.union_subset_union
      (Set.image_mono (show (normalRows v : Set (Flag.Row ι)) ⊆ (⊤ : Flag.Lattice ι)
        from fun _ _ => Submodule.mem_top))
      (Set.image_mono (show (normalRows v : Set (Flag.Row ι)) ⊆ (⊤ : Flag.Lattice ι)
        from fun _ _ => Submodule.mem_top))) h
  · exact Or.inr ⟨_,Submodule.mem_top,Flag.rowMul_single y i⟩
  · exact Or.inl ⟨_,Submodule.mem_top,Flag.rowAdd_single x i⟩

theorem normal_alg (hf : Flag.Free K x y) (hs : Flag.Strict K x y)
    (hd : Flag.dim K x y ⊤ = Fintype.card ι) (v : ι → ℚ) (j : ι) :
    IsAlgebraic (extend K (normalValues x y v)) (x j) := by
  have h := normal_upper hd v
  rw [td_union] at h
  have hl := normal_lower hf hs v
  have he : td K (normalValues x y v) = Fintype.card ι :=
    (le_trans (self_le_add_right _ _) h).antisymm hl
  rw [he] at h
  have ht : td (extend K (normalValues x y v)) (range x) = 0 :=
    td_cancel natCast_lt_aleph0
      ((h.antisymm (self_le_add_right _ _)).trans (add_zero _).symm)
  exact td_zero_iff.mp ht _ (mem_range_self j)

end SEAC.Geo
