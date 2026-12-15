import SEAC.AxUltraDeriv
import SEAC.AxLogs

/-!
# The lifted rows may have varying integer exponents

Only their logarithmic derivatives are interpreted in the ultrapower.
No operation of raising an element to a nonstandard exponent is used.
-/

noncomputable section
namespace SEAC.Ax
open Filter EAC21.Arc
open scoped Classical

variable {I ι R : Type} [Field R] {K : Flag.Base} {u : Ultrafilter I}

def vec (u : Ultrafilter I) (z : I → ι → ℂ) (i : ι) : Up u ℂ :=
  pack u (fun a => z a i)

def coeff (u : Ultrafilter I) (K : Flag.Base) (m : I → ι → ℤ) (i : ι) : Up u K :=
  pack u (fun a => (m a i : K))

theorem coeff_ne {m : I → ι → ℤ} {i : ι} (h : ∀ᶠ a in (u : Filter I), m a i ≠ 0) :
    coeff u K m i ≠ 0 :=
  pack_ne.mpr (h.mono fun _ he => by exact_mod_cast he)

theorem coeff_zero {m : I → ι → ℤ} {i : ι} (h : ∀ᶠ a in (u : Filter I), m a i = 0) :
    coeff u K m i = 0 :=
  pack_zero.mpr (h.mono fun _ he => by exact_mod_cast he)

theorem coeff_smul (u : Ultrafilter I) (K : Flag.Base) (m : I → ι → ℤ) (i : ι)
    (f : I → ℂ) :
    coeff u K m i • pack u f = pack u (fun a => (m a i : ℂ) * f a) := by
  rw [Algebra.smul_def,coeff,up_map,← map_mul]
  apply pack_eq.mpr
  exact Eventually.of_forall fun a => by simp

variable [Fintype ι]

theorem pack_sum (u : Ultrafilter I) (f : ι → I → R) :
    (∑ i, pack u (f i)) = pack u (fun a => ∑ i, f i a) := by
  rw [← map_sum]
  exact congrArg (pack u) (funext fun a => by rw [Finset.sum_apply])

theorem add_pack (u : Ultrafilter I) (K : Flag.Base) (m : I → ι → ℤ) (z : I → ι → ℂ) :
    (∑ i, coeff u K m i • vec u z i) = pack u (fun a => Flag.rowAdd (z a) (m a)) := by
  simp only [vec,coeff_smul,pack_sum,Flag.rowAdd]

theorem addMap_zero {m : I → ι → ℤ} {z : I → ι → ℂ}
    (h : ∀ᶠ a in (u : Filter I), Flag.rowAdd (z a) (m a) ∈ K) :
    addMap (liftD (K := K) u) (vec u z) (coeff u K m) = 0 := by
  obtain ⟨c,hc⟩ := (up_constant u K (fun a => Flag.rowAdd (z a) (m a))).mpr h
  rw [← add_pack u K] at hc
  funext d
  have he := congrArg (liftD u d) hc.symm
  rw [map_sum,Derivation.map_algebraMap] at he
  simp only [Derivation.map_smul] at he
  rw [addMap_apply]
  exact he

theorem log_pack (u : Ultrafilter I) (K : Flag.Base) (m : I → ι → ℤ) (y : I → ι → ℂ)
    (d : I → Derivation K ℂ ℂ) :
    logMap (Up u K) (vec u y) (coeff u K m) (liftD u d) =
      pack u (fun a => dot (fun i => d a (y a i) / y a i) (m a)) := by
  rw [logMap_apply]
  have hdiv (f g : I → ℂ) : pack u f / pack u g = pack u (fun a => f a / g a) := rfl
  simp only [dlog_apply,vec,liftD_pack,hdiv,coeff_smul,pack_sum,dot]

theorem logMap_zero {m : I → ι → ℤ} {y : I → ι → ℂ} (hy : ∀ a i, y a i ≠ 0)
    (h : ∀ᶠ a in (u : Filter I), Flag.rowMul (y a) (m a) ∈ K)
    (d : I → Derivation K ℂ ℂ) :
    logMap (Up u K) (vec u y) (coeff u K m) (liftD u d) = 0 := by
  rw [log_pack,pack_zero]
  apply h.mono
  intro a ha
  rw [← log_character (d a) _ (hy a)]
  have h0 : d a (charEval (y a) (m a)) = 0 :=
    (d a).map_algebraMap (⟨_,ha⟩ : K)
  rw [h0,zero_div]

end SEAC.Ax
