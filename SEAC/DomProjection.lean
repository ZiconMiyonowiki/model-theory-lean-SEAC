import SEAC.DomBound

/-!
# One polynomial controlling projection, growth and exceptional fibres
-/
noncomputable section
namespace SEAC.Dom
open Filter Topology Set EAC21 MvPolynomial
open scoped Classical BigOperators
variable {ι σ : Type} [Fintype ι] [Fintype σ]

open EAC21.Separating

variable {p : Ideal (MvPolynomial σ ℂ)}

def tube (F : Family p) (D : MvPolynomial F.free ℂ) (R : ℝ) : Set (Aff σ) :=
  {w | w ∈ zeroLocus ℂ p ∧ ‖F.project w‖ ≤ R ∧ eval (F.project w) D ≠ 0 ∧
    ‖(eval (F.project w) D)⁻¹‖ ≤ R}

theorem bound_base (F : Family p) (D A : MvPolynomial F.free ℂ) :
    PowBound (tube F D) (fun w => eval (F.project w) A) := by
  refine PowBound.poly F.project (fun i => ⟨1,fun R _ w hw => ?_⟩) A
  rw [pow_one]
  exact (norm_le_pi_norm _ _).trans hw.2.1

theorem bound_reciprocal (F : Family p) (D : MvPolynomial F.free ℂ) :
    PowBound (tube F D) (fun w => (eval (F.project w) D)⁻¹) := by
  exact ⟨1,fun _ _ _ hw => by rw [pow_one]; exact hw.2.2.2⟩

theorem reciprocal_eq {a b c : ℂ} (h : a = b * c) (ha : a ≠ 0) : b⁻¹ = c * a⁻¹ := by
  have hc := right_ne_zero_of_mul (h ▸ ha)
  rw [h,mul_inv_rev,← mul_assoc,mul_inv_cancel₀ hc,one_mul]

theorem bound_factor (F : Family p) (D A : MvPolynomial F.free ℂ) (h : A ∣ D) :
    PowBound (tube F D) (fun w => (eval (F.project w) A)⁻¹) := by
  obtain ⟨B,hB⟩ := h
  refine ((bound_base F D B).mul (bound_reciprocal F D)).congr fun _ _ w hw => ?_
  exact (reciprocal_eq (by rw [hB,map_mul]) hw.2.2.1).symm

/-- Shrinking the free space by one polynomial bounds the entire affine
fibre. The proof uses equations for all coordinates, including those not
occurring in any given test polynomial. -/
theorem bounded_fibres [p.IsPrime] (F : Family p) :
    ∃ L : MvPolynomial F.free ℂ, L ≠ 0 ∧
      ∀ D : MvPolynomial F.free ℂ, L ∣ D → PowBound (tube F D) (fun w => w) := by
  choose d A hA hrel using coordinate_relation F
  refine ⟨∏ i, A i (d i),Finset.prod_ne_zero_iff.mpr (fun i _ => hA i),?_⟩
  intro D hD
  apply PowBound.pi
  intro i
  have hdiv : A i (d i) ∣ D :=
    (Finset.dvd_prod_of_mem (fun j => A j (d j)) (Finset.mem_univ i)).trans hD
  refine PowBound.root (c := fun j w => eval (F.project w) (A i j)) (d i)
    (fun _ => bound_base F D _) (bound_factor F D _ hdiv) ?_ ?_
  · intro R _ w hw hn
    exact hw.2.2.1 (zero_dvd_iff.mp (hn ▸ map_dvd (eval (F.project w)) hdiv))
  · exact fun _ _ w hw => hrel i w hw.1

/-- A specified nonzero function divides the exceptional polynomial
in the coordinate ring. Thus staying off the latter avoids its zero set
at every point of every fibre. -/
structure Projection (F : Family p) (Q : MvPolynomial σ ℂ) where
  D : MvPolynomial F.free ℂ
  nonzero : D ≠ 0
  bounded : PowBound (tube F D) (fun w => w)
  divides : Ideal.Quotient.mk p Q ∣ Ideal.Quotient.mk p (rename Subtype.val D)

theorem projection_exists [p.IsPrime] (F : Family p) {Q : MvPolynomial σ ℂ} (hQ : Q ∉ p) :
    Nonempty (Projection F Q) := by
  obtain ⟨L,hL,hb⟩ := bounded_fibres F
  obtain ⟨D,hD,hd⟩ := F.multiple F.equations_le le_rfl hQ
  refine ⟨⟨L * D,mul_ne_zero hL hD,hb _ (dvd_mul_right _ _),?_⟩⟩
  rw [map_mul,map_mul]
  exact hd.trans (dvd_mul_left _ _)

namespace Projection

variable {F : Family p} {Q : MvPolynomial σ ℂ} (H : Projection F Q)

theorem nonvanishing {w : Aff σ} (hw : w ∈ zeroLocus ℂ p)
    (hd : eval (F.project w) H.D ≠ 0) : eval w Q ≠ 0 := by
  have he := map_dvd (evalPoint hw) H.divides
  rw [evalPoint_mk,evalPoint_mk,eval_rename] at he
  intro hn
  exact hd (zero_dvd_iff.mp (hn ▸ he))

theorem inv_bound (A : MvPolynomial σ ℂ) (hA : A ∣ Q) :
    PowBound (tube F H.D) (fun w => (eval w A)⁻¹) := by
  obtain ⟨r,hr⟩ := (map_dvd (Ideal.Quotient.mk p) hA).trans H.divides
  obtain ⟨B,rfl⟩ := Ideal.Quotient.mk_surjective r
  have hpi : ∀ i, PowBound (tube F H.D) (fun w => w i) := by
    obtain ⟨d,hd⟩ := H.bounded
    exact fun i => ⟨d, fun R hR w hw => (norm_le_pi_norm _ _).trans (hd R hR w hw)⟩
  refine ((PowBound.poly (fun w => w) hpi B).mul (bound_reciprocal F H.D)).congr
    fun R _ w hw => ?_
  have he := congrArg (evalPoint hw.1) hr
  rw [map_mul,evalPoint_mk,evalPoint_mk,evalPoint_mk,eval_rename] at he
  exact (reciprocal_eq he hw.2.2.1).symm

end Projection

end SEAC.Dom
