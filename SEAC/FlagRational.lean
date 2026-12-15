import SEAC.FlagMatrix

/-!
# The order isomorphism between rational row spaces and saturated lattices
-/

noncomputable section
namespace SEAC.Flag
open Set
open scoped Classical

abbrev QSpace (ι : Type) := Submodule ℚ (ι → ℚ)

variable {ι κ : Type} {U V : Lattice ι} {P Q : QSpace ι}

def ratRow : Row ι →ₗ[ℤ] (ι → ℚ) where
  toFun u := fun i => u i
  map_add' u v := by ext i; simp
  map_smul' m u := by ext i; simp [zsmul_eq_mul]

theorem ratRow_injective : Function.Injective (ratRow (ι := ι)) := by
  intro x y h
  funext i
  exact_mod_cast (show (x i : ℚ) = y i from congrFun h i)

def rational (U : Lattice ι) : QSpace ι :=
  Submodule.span ℚ (ratRow '' (U : Set (Row ι)))

def integral (P : QSpace ι) : Lattice ι := (P.restrictScalars ℤ).comap ratRow

theorem mem_integral {v : Row ι} : v ∈ integral P ↔ ratRow v ∈ P := Iff.rfl

theorem sat_integral (P : QSpace ι) : Saturated (integral P) := by
  intro m hm v hv
  rw [mem_integral,map_smul,← Int.cast_smul_eq_zsmul ℚ] at hv
  exact (P.smul_mem_iff (show (m : ℚ) ≠ 0 by exact_mod_cast hm)).mp hv

theorem rational_le : rational U ≤ P ↔ U ≤ integral P := by
  rw [rational,Submodule.span_le]
  exact ⟨fun h _ hu => h ⟨_,hu,rfl⟩,fun h _ ⟨_,hu,he⟩ => he ▸ mem_integral.mp (h hu)⟩

theorem integral_mono (h : P ≤ Q) : integral P ≤ integral Q :=
  fun _ hv => mem_integral.mpr (h (mem_integral.mp hv))

theorem rational_mono (h : U ≤ V) : rational U ≤ rational V :=
  Submodule.span_mono (image_mono h)

theorem le_integral_rational (U : Lattice ι) : U ≤ integral (rational U) :=
  rational_le.mp le_rfl

theorem rational_denominator {q : ι → ℚ} (h : q ∈ rational U) :
    ∃ m : ℤ, m ≠ 0 ∧ ∃ v ∈ U, m • q = ratRow v := by
  unfold rational at h
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v,hv,rfl⟩ := hx
    exact ⟨1,one_ne_zero,v,hv,one_smul _ _⟩
  | zero => exact ⟨1,one_ne_zero,0,U.zero_mem,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨m,hm,u,hu,he⟩ := hx
    obtain ⟨n,hn,v,hv,he'⟩ := hy
    refine ⟨m*n,mul_ne_zero hm hn,n • u + m • v,
      U.add_mem (U.smul_mem n hu) (U.smul_mem m hv),?_⟩
    rw [smul_add,map_add,map_smul,map_smul,← he,← he',← mul_smul,← mul_smul,mul_comm n m]
  | smul a x _ hx =>
    obtain ⟨m,hm,u,hu,he⟩ := hx
    refine ⟨m * (a.den : ℤ),mul_ne_zero hm (by exact_mod_cast a.den_ne_zero),
      a.num • u,U.smul_mem _ hu,?_⟩
    rw [map_smul,← he]
    simp only [← Int.cast_smul_eq_zsmul ℚ,Int.cast_mul,Int.cast_natCast,smul_smul]
    rw [mul_assoc,Rat.den_mul_eq_num,mul_comm]

theorem saturation_iff {u : Row ι} :
    u ∈ integral (rational U) ↔ ∃ m : ℤ, m ≠ 0 ∧ m • u ∈ U := by
  constructor
  · intro hu
    obtain ⟨m,hm,v,hv,he⟩ := rational_denominator (mem_integral.mp hu)
    rw [← map_smul] at he
    exact ⟨m,hm,(ratRow_injective he).symm ▸ hv⟩
  · rintro ⟨m,hm,hmu⟩
    exact sat_integral _ m hm _ (le_integral_rational U hmu)

theorem Saturated.integral_rational (hu : Saturated U) : integral (rational U) = U := by
  refine le_antisymm ?_ (le_integral_rational _)
  intro v hv
  obtain ⟨m,hm,hmv⟩ := saturation_iff.mp hv
  exact hu m hm v hmv

variable [Fintype ι]

theorem common_denominator (q : ι → ℚ) :
    ∃ m : ℕ, m ≠ 0 ∧ ∃ v : Row ι, (m : ℚ) • q = ratRow v := by
  let m := ∏ i, (q i).den
  have hm : m ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => (q i).den_ne_zero
  have hd (i : ι) : ∃ z : ℤ, (m : ℚ) * q i = z := by
    obtain ⟨d,hd⟩ : (q i).den ∣ m := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    refine ⟨d * (q i).num,?_⟩
    rw [hd,Nat.cast_mul,Int.cast_mul,Int.cast_natCast,mul_comm (↑(q i).den : ℚ),
      mul_assoc,Rat.den_mul_eq_num]
  choose v hv using hd
  exact ⟨m,hm,v,funext hv⟩

theorem rational_integral (P : QSpace ι) : rational (integral P) = P := by
  refine le_antisymm (rational_le.mpr le_rfl) ?_
  intro q hq
  obtain ⟨m,hm,v,e⟩ := common_denominator q
  have hv : v ∈ integral P := mem_integral.mpr (e ▸ P.smul_mem (m : ℚ) hq)
  apply ((rational (integral P)).smul_mem_iff (show (m : ℚ) ≠ 0 by exact_mod_cast hm)).mp
  rw [e]
  exact mem_integral.mp (le_integral_rational _ hv)

def latticeOrder (ι : Type) [Fintype ι] :
    {U : Lattice ι // Saturated U} ≃o QSpace ι where
  toFun U := rational U.val
  invFun P := ⟨integral P,sat_integral P⟩
  left_inv U := Subtype.ext U.property.integral_rational
  right_inv P := rational_integral P
  map_rel_iff' := by
    intro U V
    change rational U.val ≤ rational V.val ↔ U.val ≤ V.val
    rw [rational_le,V.property.integral_rational]

end SEAC.Flag
