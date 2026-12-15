import SEAC.OnPlane
import SEAC.SlowBound

/-!
# Height of the nonperiodic coefficients in terms of the actual radius

The defining equations first give a bound in terms of the unknown
height of the entire rational table. The period numerator estimate
and the subpolynomial majorant then remove that dependence.
-/

noncomputable section
namespace SEAC.Pos
open Func

theorem least_height {κ : Type} [Fintype κ] (q : κ → ℚ) :
    ∃ H : ℕ, 1 ≤ H ∧ HeightLE q H ∧ ∀ n, 1 ≤ n → HeightLE q n → H ≤ n := by
  classical
  let h := fun j => max (q j).num.natAbs (q j).den
  let m := Finset.univ.sup h
  refine ⟨max 1 m,le_max_left _ _,fun i => ?_,fun n hn he => max_le hn ?_⟩
  · exact max_le_iff.mp ((Finset.le_sup (f := h) (Finset.mem_univ i)).trans
      (le_max_right _ _))
  · exact Finset.sup_le fun j _ => max_le (he j).1 (he j).2

variable {ι η : Type} [Fintype ι] [Fintype η] {A : Submodule ℚ ℂ} {a : η → ℂ}

theorem position_bound (ha : Parameters A a) (P : Family ι) (s : Finset ι) :
    ∃ g : ℕ → ℕ, Slow g ∧
      ∀ (z : ι → ℂ) (q : ι → s ⊕ η → ℚ) (r : ι → ℚ),
      Table A a z s q r → Along P a Rel.tau (fun _ => 1) (pack q r) (Complex.exp ∘ z) →
      ∀ R : ℕ, ‖z‖ ≤ R → ∀ i, HeightLE (q i) (g R) ∧ (r i).den ≤ g R := by
  obtain ⟨f,hf,hs⟩ := short_on_plane P a s
  let B := ⌈‖a‖⌉₊ + 1
  let C := (Fintype.card (s ⊕ η) + 1) * B
  obtain ⟨g,hg,hg'⟩ := (hf.add (Slow.const 1)).majorant C
  refine ⟨g,hg,fun z q r h he R hR => ?_⟩
  obtain ⟨H,hH,hq,hmin⟩ := least_height (pack q r)
  let M := B * (R+1)
  let N := f H + 1
  have hB : 1 ≤ B := Nat.succ_pos _
  have hz (i : ι) : ‖z i‖ ≤ M := by
    have hRM : R ≤ M := le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left _ hB)
    exact (norm_le_pi_norm z i).trans (hR.trans (by exact_mod_cast hRM))
  have hu (j : s ⊕ η) : ‖support z s a j‖ ≤ M := by
    rcases j with j|j
    · exact hz j
    · have hb : ⌈‖a‖⌉₊ ≤ M := le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
      exact (norm_le_pi_norm a j).trans ((Nat.le_ceil _).trans (by exact_mod_cast hb))
  have he' (i : ι) := period_bound (base_independent ha h.ind) (h.eqn i)
    ((hs A z q r h he H hH hq i).mono (Nat.le_succ _)) (hz i) hu
  have hN : 1 ≤ N := Nat.succ_pos _
  have hCM : C * (R+1) = (Fintype.card (s ⊕ η) + 1) * M := mul_assoc _ _ _
  have hn : N ≤ C * (R+1) * N :=
    Nat.le_mul_of_pos_left _ (by unfold C B; positivity)
  have hH' : H ≤ C * (R+1) * N := by
    apply hmin _ (hN.trans hn)
    rintro ⟨i,j|j|j⟩
    · have ht := (he' i).1 (.inl j)
      exact ⟨ht.1.trans hn,ht.2.trans hn⟩
    · have ht := (he' i).1 (.inr j)
      exact ⟨ht.1.trans hn,ht.2.trans hn⟩
    · exact ⟨(he' i).2.2.trans_eq (congrArg (· * N) hCM.symm),(he' i).2.1.trans hn⟩
  have hgN : N ≤ g R := hg' R H hH'
  exact fun i => ⟨fun j => ⟨((he' i).1 j).1.trans hgN,((he' i).1 j).2.trans hgN⟩,
    (he' i).2.1.trans hgN⟩

end SEAC.Pos
