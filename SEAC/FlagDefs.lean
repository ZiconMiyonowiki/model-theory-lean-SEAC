import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# Synchronous rank, strict blocks and bounded critical flags

The tuple represents a generic point over K. An actual member of its
field-automorphism orbit has the very same algebraic relations over K.
The multiplicative translation has already been absorbed into Y.
-/

noncomputable section
namespace SEAC.Flag
open Set Cardinal
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ]

abbrev Base := IntermediateField ℚ ℂ
abbrev Row (ι : Type) := ι → ℤ
abbrev Lattice (ι : Type) := Submodule ℤ (Row ι)

def FiniteBase (K : Base) : Prop := Algebra.trdeg ℚ K < ℵ₀

def td (K : Base) (S : Set ℂ) : Cardinal :=
  Algebra.trdeg K (IntermediateField.adjoin K S)

def rowAdd (X : ι → ℂ) (u : Row ι) : ℂ := ∑ i, (u i : ℂ) * X i

def rowMul (Y : ι → ℂ) (u : Row ι) : ℂ := ∏ i, Y i ^ u i

def values (X Y : ι → ℂ) (U : Lattice ι) : Set ℂ :=
  rowAdd X '' (U : Set (Row ι)) ∪ rowMul Y '' (U : Set (Row ι))

def dim (K : Base) (X Y : ι → ℂ) (U : Lattice ι) : Cardinal :=
  td K (values X Y U)

def adim (K : Base) (X : ι → ℂ) : Cardinal := td K (range X)

def rank (U : Lattice ι) : ℕ := Module.finrank ℤ U

def Saturated (U : Lattice ι) : Prop :=
  ∀ m : ℤ, m ≠ 0 → ∀ v : Row ι, m • v ∈ U → v ∈ U

def Free (K : Base) (X Y : ι → ℂ) : Prop :=
  ∀ u : Row ι, u ≠ 0 → Transcendental K (rowAdd X u) ∧ Transcendental K (rowMul Y u)

def Rotund (K : Base) (X Y : ι → ℂ) : Prop :=
  ∀ U : Lattice ι, Saturated U → (rank U : Cardinal) ≤ dim K X Y U

def Critical (K : Base) (X Y : ι → ℂ) (U : Lattice ι) : Prop :=
  Saturated U ∧ dim K X Y U = rank U

def ProperCritical (K : Base) (X Y : ι → ℂ) : Prop :=
  ∃ U : Lattice ι, Critical K X Y U ∧ 0 < rank U ∧ rank U < Fintype.card ι

def Strict (K : Base) (X Y : ι → ℂ) : Prop :=
  Rotund K X Y ∧ ¬ ProperCritical K X Y

def Adjacent (K : Base) (X Y : ι → ℂ) (U V : Lattice ι) : Prop :=
  Critical K X Y U ∧ Critical K X Y V ∧ U < V ∧
    ∀ W, Critical K X Y W → U < W → W < V → False

inductive Chain (K : Base) (X Y : ι → ℂ) (b : ℕ) (U : Lattice ι) :
    Lattice ι → Prop
  | refl : Chain K X Y b U U
  | step {V W} : Chain K X Y b U V → Adjacent K X Y V W →
      rank W ≤ rank V + b → Chain K X Y b U W

def ShortFlag (K : Base) (X Y : ι → ℂ) : Prop := Chain K X Y 4 ⊥ ⊤

def Fixes (σ : ℂ ≃+* ℂ) (K : Base) : Prop := ∀ t ∈ K, σ t = t

def Solved (K : Base) (X Y : ι → ℂ) : Prop :=
  ∃ σ : ℂ ≃+* ℂ, Fixes σ K ∧ ∀ i, σ (Y i) = Complex.exp (σ (X i))

def RelativeSC (K : Base) (A : Submodule ℚ ℂ) : Prop :=
  (∀ t ∈ A, t ∈ K ∧ Complex.exp t ∈ K) ∧
  ∀ {ι : Type} [Fintype ι] (z : ι → ℂ), LinearIndependent ℚ (A.mkQ ∘ z) →
    (Fintype.card ι : Cardinal) ≤ td K (range z ∪ range (Complex.exp ∘ z))

def StrictInput (eligible : ℕ → Cardinal → Prop) : Prop :=
  ∀ {ι : Type} [Fintype ι] (K : Base) (X Y : ι → ℂ), FiniteBase K →
    (∀ i, Y i ≠ 0) → Free K X Y → Strict K X Y →
    dim K X Y ⊤ = Fintype.card ι → 0 < Fintype.card ι →
    eligible (Fintype.card ι) (adim K X) → Solved K X Y

def BasicCases (n : ℕ) (p : Cardinal) : Prop := n ≤ 4 ∨ p ≤ 2 ∨ p = n

def Cases (K : Base) (X Y : ι → ℂ) : Prop :=
  Fintype.card ι ≤ 4 ∨ (Fintype.card ι = 5 ∧ ProperCritical K X Y) ∨
    ShortFlag K X Y ∨ adim K X ≤ 2 ∨ adim K X = Fintype.card ι

end SEAC.Flag
