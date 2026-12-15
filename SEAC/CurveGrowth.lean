import EAC21.Growth
import EAC21.Coordinates
import EAC21.Annulus

/-!
# Converting a positive annular count to a uniform integer scale
-/

noncomputable section
namespace SEAC.Curve
open Filter EAC21
open scoped Classical

variable {ι : Type} [Fintype ι]

theorem integer_scale {P : Aff ι → Prop} {d D : ℕ} {c A : ℝ}
    (hd : 0 < d) (hc : 0 < c)
    (h : ∀ᶠ R : ℝ in atTop, ∃ S : Finset (Aff ι), c * R ^ d ≤ (S.card : ℝ) ∧
      ∀ z ∈ S, P z ∧ ‖z‖ ≤ A * R ^ D) :
    ∃ b : ℕ, ∀ᶠ m : ℕ in atTop, ∃ S : Finset (Aff ι), m ≤ S.card ∧
      ∀ z ∈ S, P z ∧ ‖z‖ ≤ ((m ^ b : ℕ) : ℝ) := by
  have ht : Tendsto (fun m : ℕ => (m : ℝ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
  have hn : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine ⟨2*D+1,?_⟩
  filter_upwards [ht.eventually h,hn.eventually (eventually_ge_atTop (1 / c)),
    hn.eventually (eventually_ge_atTop A),ht.eventually (eventually_ge_atTop 1)]
    with m hm hm' hA h1
  obtain ⟨S,hS,hz⟩ := hm
  refine ⟨S,?_,fun z hmem => ⟨(hz z hmem).1,(hz z hmem).2.trans ?_⟩⟩
  · have he := (div_le_iff₀ hc).mp hm'
    have hle : (m : ℝ) ≤ S.card := calc
      (m : ℝ) = 1 * m := (one_mul _).symm
      _ ≤ ((m : ℝ) * c) * m := mul_le_mul_of_nonneg_right he (by positivity)
      _ = c * (m : ℝ)^2 := by ring
      _ ≤ c * ((m : ℝ)^2)^d := mul_le_mul_of_nonneg_left
        (le_self_pow₀ h1 hd.ne') hc.le
      _ ≤ _ := hS
    exact_mod_cast hle
  · rw [Nat.cast_pow,pow_succ _ (2*D),pow_mul,mul_comm (_ ^ D)]
    exact mul_le_mul_of_nonneg_right hA (by positivity)

theorem finite_avoid {α : Type} {S T : Finset α} {m : ℕ} (hS : m ≤ S.card)
    (hT : T.card < m) : ∃ z ∈ S, z ∉ T := by
  by_contra! hn
  exact (hT.trans_le hS).not_ge (Finset.card_le_card hn)

end SEAC.Curve
