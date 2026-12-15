import Mathlib.Order.Filter.FilterProduct
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Algebraic.Integral

/-!
# Uniform polynomial degrees in an ultrapower

This ring consists of values at a fixed tuple x. The coefficients of a
polynomial may vary along the sequence. Its degree has a single bound.
-/

noncomputable section
namespace SEAC.Elim
open Filter MvPolynomial

variable {K E : Type} [Field K] [Field E] [Algebra K E] {ι : Type}

def ultra : Ultrafilter ℕ := Ultrafilter.of atTop

abbrev U (E : Type) := Germ (ultra : Filter ℕ) E

def seq : (ℕ → E) →+* U E := Germ.coeRingHom _

def diag : E →+* U E where
  toFun c := seq (fun _ => c)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem seq_eq {f g : ℕ → E} :
    seq f = seq g ↔ ∀ᶠ i in (ultra : Filter ℕ), f i = g i := Germ.coe_eq

theorem seq_ne {f : ℕ → E} :
    seq f ≠ 0 ↔ ∀ᶠ i in (ultra : Filter ℕ), f i ≠ 0 := by
  change (seq f ≠ seq (fun _ => (0 : E))) ↔ _
  rw [Ne,seq_eq,Ultrafilter.eventually_not]

def values (K : Type) [Field K] [Algebra K E] (x : ι → E) : Subring (U E) where
  carrier := {a | ∃ (d : ℕ) (p : ℕ → MvPolynomial ι K),
    (∀ n, (p n).totalDegree ≤ d) ∧ a = seq (fun n => aeval x (p n))}
  zero_mem' := ⟨0,fun _ => 0,by simp,seq_eq (f := fun _ => (0:E)) |>.mpr
    (Eventually.of_forall fun _ => (map_zero _).symm)⟩
  one_mem' := ⟨0,fun _ => 1,by simp,seq_eq (f := fun _ => (1:E)) |>.mpr
    (Eventually.of_forall fun _ => (map_one _).symm)⟩
  add_mem' := by
    rintro _ _ ⟨d,p,hp,rfl⟩ ⟨e,q,hq,rfl⟩
    exact ⟨max d e,fun n => p n + q n,
      fun n => (totalDegree_add _ _).trans (max_le_max (hp n) (hq n)),
      seq_eq (f := fun n => aeval x (p n) + aeval x (q n)) |>.mpr
        (Eventually.of_forall fun n => (map_add _ _ _).symm)⟩
  neg_mem' := by
    rintro _ ⟨d,p,hp,rfl⟩
    exact ⟨d,fun n => -p n,fun n => by rw [totalDegree_neg]; exact hp n,
      seq_eq (f := fun n => -aeval x (p n)) |>.mpr
        (Eventually.of_forall fun n => (map_neg _ _).symm)⟩
  mul_mem' := by
    rintro _ _ ⟨d,p,hp,rfl⟩ ⟨e,q,hq,rfl⟩
    exact ⟨d+e,fun n => p n * q n,fun n => (totalDegree_mul ..).trans (Nat.add_le_add (hp n) (hq n)),
      seq_eq (f := fun n => aeval x (p n) * aeval x (q n)) |>.mpr
        (Eventually.of_forall fun n => (map_mul _ _ _).symm)⟩

theorem values_const (x : ι → E) (a : ℕ → K) :
    seq (fun n => algebraMap K E (a n)) ∈ values K x := by
  exact ⟨0,fun n => C (a n),by simp,seq_eq.mpr
    (Eventually.of_forall fun _ => (aeval_C _ _).symm)⟩

theorem values_diag (x : ι → E) {v : E} (hv : v ∈ Algebra.adjoin K (Set.range x)) :
    diag v ∈ values K x := by
  rw [Algebra.adjoin_range_eq_range_aeval] at hv
  obtain ⟨p,rfl⟩ := hv
  exact ⟨p.totalDegree,fun _ => p,fun _ => le_rfl,rfl⟩

end SEAC.Elim
