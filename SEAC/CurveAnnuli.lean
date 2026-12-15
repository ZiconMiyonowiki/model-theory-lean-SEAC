import SEAC.CurveGrowth
import EAC21.AnnularAvoidance

/-!
# Distinct transverse logarithms of polynomially bounded size

An active pole bounds the multiplicity of the map from the annulus.
The height estimate is separate and uses all coordinates, including
any coordinates absent from the chosen hypersurface equation.
-/

noncomputable section
namespace SEAC.Curve
open EAC21 EAC21.Torus Filter Topology
open scoped Classical

variable {ι : Type} [Fintype ι] {B : Set (Aff ι)} {V Z : Set (Ambient ι)}

theorem card_pole (a : Aff ι) (m : ι → ℤ) (f : ℂ → Aff ι)
    {k : ℕ} (hk : 0 < k) (S : Finset ℂ)
    (hf : ∀ t ∈ S, addRow m (translate a (f t)) = (t ^ k)⁻¹) :
    S.card ≤ (S.image f).card * k := by
  apply (card_le_pole_image_mul a m f hk S hf).trans
  have he : (S.image (fun t => graph (expMap a) (f t))) =
      (S.image f).image (graph (expMap a)) := by rw [Finset.image_image]; rfl
  rw [he]
  exact Nat.mul_le_mul_right k Finset.card_image_le

theorem bounded_annuli (h : Geometric B V) (hproper : V ≠ B ×ˢ torus ι)
    (a : Aff ι) (ha : a ∈ torus ι) (hZ : ClosedIn Z V) (hlt : Z ⊂ V) :
    ∃ (d D : ℕ) (c A : ℝ), 0 < d ∧ d ≤ D ∧ 0 < c ∧ 0 < A ∧
      ∀ᶠ R : ℝ in atTop, ∃ S : Finset (Aff ι), c * R ^ d ≤ (S.card : ℝ) ∧
      ∀ z ∈ S, (RelativeTransverse B V (expMap a) z ∧ graph (expMap a) z ∉ Z) ∧
        ‖z‖ ≤ A * R ^ D := by
  obtain ⟨f,hf,_,⟨m,k,_,hk,hpow⟩,d,κ,s,hd,hκ,hmain,hreg⟩ :=
    annular_avoidance h hproper a ha Z hZ hlt
  obtain ⟨D,hD,ho⟩ := common_pole_bound f d
  have hA : ∀ᶠ R in atTop, ∀ t ∈ s R, Annulus R t :=
    hreg.mono fun _ he t ht => (he t ht).1
  obtain ⟨A,hApos,hbound⟩ := phaseGrowth_of_orders hf ho hA
  let b := κ * ((2 : ℝ) ^ d - 1)
  have hb : 0 < b := mul_pos hκ (sub_pos.mpr (one_lt_pow₀ (by norm_num) hd.ne'))
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  refine ⟨d,D,b / 2 / k,A,hd,hD,by positivity,hApos,?_⟩
  unfold MainTerm at hmain
  filter_upwards [hmain.eventually_const_lt (half_lt_self hb),hreg,hbound,
    eventually_on_annulus hpow,eventually_gt_atTop (0 : ℝ)] with R hr hs hg hp hR
  refine ⟨(s R).image f,?_,?_⟩
  · have hc : (s R).card ≤ ((s R).image f).card * k :=
      card_pole a m f hk (s R) (fun t ht => hp t (hs t ht).1)
    rw [Real.rpow_natCast] at hr
    rw [div_mul_eq_mul_div,div_le_iff₀ hk']
    exact (lt_div_iff₀ (pow_pos hR d) |>.mp hr).le.trans (by exact_mod_cast hc)
  · intro z hz
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨_,_,_,hne,htr⟩ := hs t ht
    refine ⟨⟨htr,hne⟩,(pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_⟩
    intro i
    simpa only [Real.rpow_natCast] using hg t ht i

theorem transverse (h : Geometric B V) (hproper : V ≠ B ×ˢ torus ι)
    (a : Aff ι) (ha : a ∈ torus ι) (hZ : ClosedIn Z V) (hlt : Z ⊂ V) :
    ∃ b : ℕ, ∀ᶠ m : ℕ in atTop, ∃ S : Finset (Aff ι), m ≤ S.card ∧
      ∀ z ∈ S, (RelativeTransverse B V (expMap a) z ∧ graph (expMap a) z ∉ Z) ∧
        ‖z‖ ≤ ((m ^ b : ℕ) : ℝ) := by
  obtain ⟨_,_,_,_,hd,_,hc,_,ht⟩ := bounded_annuli h hproper a ha hZ hlt
  exact integer_scale hd hc ht

end SEAC.Curve
