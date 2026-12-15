import SEAC.FlagSaturation
import SEAC.FlagChain

/-!
# Maximal flags in the rational Grassmannian
-/

noncomputable section
namespace SEAC.Flag
open Set Cardinal
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ]


variable {K : Base} {X Y : ι → ℂ}
variable {U V : Lattice ι} {P Q : QSpace ι} {b : ℕ}

omit [Fintype ι] in
theorem integral_bot (ι : Type) : integral (⊥ : QSpace ι) = ⊥ := by
  apply eq_bot_iff.mpr
  intro v hv
  apply ratRow_injective
  rw [map_zero]
  exact mem_integral.mp hv

omit [Fintype ι] in
theorem integral_top (ι : Type) : integral (⊤ : QSpace ι) = ⊤ :=
  eq_top_iff.mpr fun _ _ => mem_integral.mpr Submodule.mem_top

theorem integral_le_iff : integral P ≤ integral Q ↔ P ≤ Q := by
  refine ⟨fun h => ?_,integral_mono⟩
  simpa only [rational_integral] using rational_mono h

theorem integral_lt_iff : integral P < integral Q ↔ P < Q := by
  simp only [lt_iff_le_not_ge,integral_le_iff]

def QRotund (K : Base) (X Y : ι → ℂ) : Prop :=
  ∀ P : QSpace ι, (Module.finrank ℚ P : Cardinal) ≤ qDim K X Y P

def QCritical (K : Base) (X Y : ι → ℂ) (P : QSpace ι) : Prop :=
  qDim K X Y P = Module.finrank ℚ P

def QProperCritical (K : Base) (X Y : ι → ℂ) : Prop :=
  ∃ P : QSpace ι, QCritical K X Y P ∧ 0 < Module.finrank ℚ P ∧
    Module.finrank ℚ P < Fintype.card ι

def QAdjacent (K : Base) (X Y : ι → ℂ) (P Q : QSpace ι) : Prop :=
  QCritical K X Y P ∧ QCritical K X Y Q ∧ P < Q ∧
    ∀ R, QCritical K X Y R → P < R → R < Q → False

inductive QChain (K : Base) (X Y : ι → ℂ) (b : ℕ) (P : QSpace ι) :
    QSpace ι → Prop
  | refl : QChain K X Y b P P
  | step {Q R} : QChain K X Y b P Q → QAdjacent K X Y Q R →
      Module.finrank ℚ R ≤ Module.finrank ℚ Q + b → QChain K X Y b P R

def QShortFlag (K : Base) (X Y : ι → ℂ) : Prop := QChain K X Y 4 ⊥ ⊤

def QCases (K : Base) (X Y : ι → ℂ) : Prop :=
  Fintype.card ι ≤ 4 ∨ (Fintype.card ι = 5 ∧ QProperCritical K X Y) ∨
    QShortFlag K X Y ∨ adim K X ≤ 2 ∨ adim K X = Fintype.card ι

theorem qRotund_iff : QRotund K X Y ↔ Rotund K X Y := by
  constructor
  · intro h U _
    simpa only [qDim_rational,rank_rational] using h (rational U)
  · intro h P
    rw [qDim,← rank_integral]
    exact h _ (sat_integral _)

theorem qCritical_iff : QCritical K X Y P ↔ Critical K X Y (integral P) := by
  rw [QCritical,qDim,Critical,rank_integral,and_iff_right (sat_integral P)]

theorem critical_rational (hc : Critical K X Y U) : QCritical K X Y (rational U) := by
  rwa [qCritical_iff,hc.1.integral_rational]

theorem qProperCritical_iff : QProperCritical K X Y ↔ ProperCritical K X Y := by
  constructor
  · rintro ⟨P,hp,h1,h2⟩
    exact ⟨_,qCritical_iff.mp hp,by rw [rank_integral]; exact h1,by rw [rank_integral]; exact h2⟩
  · rintro ⟨U,hu,h1,h2⟩
    exact ⟨_,critical_rational hu,by rw [rank_rational]; exact h1,by rw [rank_rational]; exact h2⟩

theorem qAdjacent_iff : QAdjacent K X Y P Q ↔ Adjacent K X Y (integral P) (integral Q) := by
  unfold QAdjacent Adjacent
  rw [qCritical_iff,qCritical_iff,integral_lt_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h U hu h1 h2
    exact h _ (critical_rational hu)
      (integral_lt_iff.mp (by rwa [hu.1.integral_rational]))
      (integral_lt_iff.mp (by rwa [hu.1.integral_rational]))
  · exact fun h _ hp h1 h2 =>
      h _ (qCritical_iff.mp hp) (integral_lt_iff.mpr h1) (integral_lt_iff.mpr h2)

theorem adjacent_rational (ha : Adjacent K X Y U V) :
    QAdjacent K X Y (rational U) (rational V) := by
  rwa [qAdjacent_iff,ha.1.1.integral_rational,ha.2.1.1.integral_rational]

theorem Chain.rationalImage (hc : Chain K X Y b U V) :
    QChain K X Y b (rational U) (rational V) := by
  induction hc with
  | refl => exact .refl
  | step _ ha hb ih =>
    exact .step ih (adjacent_rational ha) (by rw [rank_rational,rank_rational]; exact hb)

theorem qChain_iff : QChain K X Y b P Q ↔ Chain K X Y b (integral P) (integral Q) := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | step _ ha hb ih =>
      exact .step ih (qAdjacent_iff.mp ha) (by rw [rank_integral,rank_integral]; exact hb)
  · intro h
    simpa only [rational_integral] using h.rationalImage

theorem qShortFlag_iff : QShortFlag K X Y ↔ ShortFlag K X Y := by
  rw [QShortFlag,ShortFlag,qChain_iff,integral_bot,integral_top]

theorem qCases_iff : QCases K X Y ↔ Cases K X Y := by
  rw [QCases,Cases,qProperCritical_iff,qShortFlag_iff]

end SEAC.Flag
