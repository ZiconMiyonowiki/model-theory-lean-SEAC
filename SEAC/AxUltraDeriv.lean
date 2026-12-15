import SEAC.AxUltra
import SEAC.AxDeriv

/-!
# All sequences of relative derivations and their common constants
-/

noncomputable section
namespace SEAC.Ax
open Filter EAC21.Arc
open scoped Classical

variable {I ι : Type} {K : Flag.Base}

def liftFun (u : Ultrafilter I) (d : I → Derivation K ℂ ℂ) : Up u ℂ → Up u ℂ :=
  Germ.map' (fun f i => d i (f i)) (fun _ _ he => he.mono fun i hi => congrArg (d i) hi)

def liftD (u : Ultrafilter I) (d : I → Derivation K ℂ ℂ) :
    Derivation (Up u K) (Up u ℂ) (Up u ℂ) where
  toFun := liftFun u d
  map_add' x y := by
    obtain ⟨a,rfl⟩ := pack_surjective u x
    obtain ⟨b,rfl⟩ := pack_surjective u y
    change pack u (fun i => d i (a i + b i)) = pack u (fun i => d i (a i) + d i (b i))
    exact pack_eq.mpr (Eventually.of_forall fun i => map_add (d i) _ _)
  map_smul' c x := by
    obtain ⟨a,rfl⟩ := pack_surjective u c
    obtain ⟨b,rfl⟩ := pack_surjective u x
    change pack u (fun i => d i (a i • b i)) = pack u (fun i => a i • d i (b i))
    exact pack_eq.mpr (Eventually.of_forall fun i => (d i).map_smul _ _)
  map_one_eq_zero' := by
    change pack u (fun i => d i 1) = 0
    exact pack_zero.mpr (Eventually.of_forall fun i => (d i).map_one_eq_zero)
  leibniz' x y := by
    obtain ⟨a,rfl⟩ := pack_surjective u x
    obtain ⟨b,rfl⟩ := pack_surjective u y
    change pack u (fun i => d i (a i * b i)) =
      pack u (fun i => a i • d i (b i) + b i • d i (a i))
    exact pack_eq.mpr (Eventually.of_forall fun i => (d i).leibniz _ _)

theorem liftD_pack (u : Ultrafilter I) (d : I → Derivation K ℂ ℂ) (f : I → ℂ) :
    liftD u d (pack u f) = pack u (fun i => d i (f i)) := rfl

theorem liftD_constants (u : Ultrafilter I) (K : Flag.Base) [IsAlgClosed K] :
    CommonConstants (liftD (K := K) u) := by
  intro x hx
  obtain ⟨f,rfl⟩ := pack_surjective u x
  rw [up_constant]
  have hex (i : I) : ∃ d : Derivation K ℂ ℂ, d (f i) = 0 → f i ∈ K := by
    by_cases hi : f i ∈ K
    · exact ⟨0,fun _ => hi⟩
    · by_contra! he
      obtain ⟨c,hc⟩ := all_constants (K := K) (f i) (fun d => (he d).1)
      rw [← hc] at hi
      exact hi c.property
  choose d hd using hex
  have he := hx d
  rw [liftD_pack,pack_zero] at he
  exact he.mono hd

end SEAC.Ax
