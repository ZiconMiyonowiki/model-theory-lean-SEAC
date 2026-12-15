import SEAC.FlagDefs
import Mathlib.Order.Filter.FilterProduct
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# The diagonal copy and the enlarged constants of an ultrapower
-/

noncomputable section
namespace SEAC.Ax
open Set Filter
open scoped Classical

variable {I R S : Type} [Field R] [Field S]

abbrev Up (u : Ultrafilter I) (R : Type) := Germ (u : Filter I) R

def pack (u : Ultrafilter I) : (I → R) →+* Up u R := Germ.coeRingHom _

theorem pack_eq {u : Ultrafilter I} {f g : I → R} :
    pack u f = pack u g ↔ ∀ᶠ i in (u : Filter I), f i = g i := Germ.coe_eq

theorem pack_zero {u : Ultrafilter I} {f : I → R} :
    pack u f = 0 ↔ ∀ᶠ i in (u : Filter I), f i = 0 :=
  pack_eq (g := fun _ => 0)

theorem pack_ne {u : Ultrafilter I} {f : I → R} :
    pack u f ≠ 0 ↔ ∀ᶠ i in (u : Filter I), f i ≠ 0 := by
  rw [Ne,pack_zero,Ultrafilter.eventually_not]

theorem pack_surjective (u : Ultrafilter I) : Function.Surjective (pack (R := R) u) := by
  intro x
  induction x using Germ.inductionOn with
  | _ f => exact ⟨f,rfl⟩

def diag (u : Ultrafilter I) (R : Type) [Field R] : R →+* Up u R where
  toFun x := pack u (fun _ => x)
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_one' := rfl
  map_zero' := rfl

def upMap (u : Ultrafilter I) (f : R →+* S) : Up u R →+* Up u S where
  toFun := Germ.map f
  map_add' x y := by
    obtain ⟨a,rfl⟩ := pack_surjective u x
    obtain ⟨b,rfl⟩ := pack_surjective u y
    change pack u (fun i => f (a i + b i)) = pack u (fun i => f (a i) + f (b i))
    exact pack_eq.mpr (Eventually.of_forall fun i => map_add f (a i) (b i))
  map_mul' x y := by
    obtain ⟨a,rfl⟩ := pack_surjective u x
    obtain ⟨b,rfl⟩ := pack_surjective u y
    change pack u (fun i => f (a i * b i)) = pack u (fun i => f (a i) * f (b i))
    exact pack_eq.mpr (Eventually.of_forall fun i => map_mul f (a i) (b i))
  map_one' := by
    change pack u (fun _ => f 1) = pack u (fun _ => 1)
    rw [map_one]
  map_zero' := by
    change pack u (fun _ => f 0) = pack u (fun _ => 0)
    rw [map_zero]

scoped instance diagonalAlgebra (u : Ultrafilter I) (R : Type) [Field R] :
    Algebra R (Up u R) where
  toSMul := inferInstance
  algebraMap := diag u R
  commutes' := fun _ _ => mul_comm _ _
  smul_def' := by
    intro c x
    obtain ⟨f,rfl⟩ := pack_surjective u x
    rfl

scoped instance upCharZero (u : Ultrafilter I) (R : Type) [Field R] [CharZero R] :
    CharZero (Up u R) :=
  ⟨fun a b h => by
    have he : (a : R) = b := (diag u R).injective (by rw [map_natCast,map_natCast,h])
    exact_mod_cast he⟩

scoped instance downAlgebra (u : Ultrafilter I) (K : Flag.Base) : Algebra K (Up u ℂ) where
  toSMul := inferInstance
  algebraMap := (diag u ℂ).comp (algebraMap K ℂ)
  commutes' := fun _ _ => mul_comm _ _
  smul_def' := by
    intro c x
    obtain ⟨f,rfl⟩ := pack_surjective u x
    rfl

scoped instance upAlgebra (u : Ultrafilter I) (K : Flag.Base) :
    Algebra (Up u K) (Up u ℂ) where
  toSMul := inferInstance
  algebraMap := upMap u (algebraMap K ℂ)
  commutes' := fun _ _ => mul_comm _ _
  smul_def' := by
    intro c x
    obtain ⟨g,rfl⟩ := pack_surjective u c
    obtain ⟨f,rfl⟩ := pack_surjective u x
    rfl

scoped instance upTower (u : Ultrafilter I) (K : Flag.Base) :
    IsScalarTower K (Up u K) (Up u ℂ) := IsScalarTower.of_algebraMap_eq fun _ => rfl

theorem down_map (u : Ultrafilter I) (K : Flag.Base) (x : K) :
    algebraMap K (Up u ℂ) x = pack u (fun _ => (x : ℂ)) := rfl

theorem up_map (u : Ultrafilter I) (K : Flag.Base) (f : I → K) :
    algebraMap (Up u K) (Up u ℂ) (pack u f) = pack u (fun i => (f i : ℂ)) := rfl

theorem up_constant (u : Ultrafilter I) (K : Flag.Base) (f : I → ℂ) :
    (∃ c : Up u K, algebraMap (Up u K) (Up u ℂ) c = pack u f) ↔
    ∀ᶠ i in (u : Filter I), f i ∈ K := by
  constructor
  · rintro ⟨c,he⟩
    obtain ⟨g,rfl⟩ := pack_surjective u c
    rw [up_map,pack_eq] at he
    exact he.mono fun i hi => hi ▸ (g i).property
  · intro h
    let g : I → K := fun i => if h : f i ∈ K then ⟨_,h⟩ else 0
    refine ⟨pack u g,?_⟩
    rw [up_map,pack_eq]
    exact h.mono fun i hi => by simp [g,hi]

end SEAC.Ax
