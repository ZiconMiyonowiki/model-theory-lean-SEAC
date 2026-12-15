import SEAC.FuncUltra
import SEAC.FuncSlopes

/-! One standard polynomial equation over the field of a slice lifts to a
sequence of nonzero equations with both degrees bounded. -/

open Polynomial
noncomputable section
namespace SEAC.Func

open Filter

lemma polynomial_slice {K : Subfield ℂ} {t : ℂ} {z : HField}
    (hz : z ∈ Algebra.adjoin (starField K) {fixC t}) :
    ∃ D : ℕ, ∃ p : ℕ → K[X], (∀ n, (p n).natDegree ≤ D) ∧
      germ (fun n => (p n).aeval t) = z := by
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    obtain rfl : x = fixC t := Set.mem_singleton_iff.mp hx
    refine ⟨1, fun _ => X, fun _ => natDegree_X_le, ?_⟩
    simp only [aeval_X]
    rfl
  | algebraMap r =>
    obtain ⟨a,ha⟩ := r.2
    refine ⟨0, fun n => C (a n), fun _ => (natDegree_C _).le, ?_⟩
    simp only [aeval_C]
    exact ha
  | add x y _ _ hx hy =>
    obtain ⟨D,p,hp,rfl⟩ := hx
    obtain ⟨E,q,hq,rfl⟩ := hy
    refine ⟨max D E, fun n => p n + q n, fun n =>
      (natDegree_add_le _ _).trans (max_le_max (hp n) (hq n)), ?_⟩
    simp only [map_add]
    exact map_add germ (fun n => (p n).aeval t) (fun n => (q n).aeval t)
  | mul x y _ _ hx hy =>
    obtain ⟨D,p,hp,rfl⟩ := hx
    obtain ⟨E,q,hq,rfl⟩ := hy
    refine ⟨D+E, fun n => p n * q n, fun n =>
      natDegree_mul_le.trans (Nat.add_le_add (hp n) (hq n)), ?_⟩
    simp only [map_mul]
    exact map_mul germ (fun n => (p n).aeval t) (fun n => (q n).aeval t)

lemma slice_lift {K : Subfield ℂ} {t : ℂ} {y : ℕ → ℂ}
    (hy : germ y ∈ ac (extend (starField K) (fixC t))) :
    ∃ D, ∀ᶠ n in hyperfilter ℕ, SliceEq K t (y n) D := by
  have hh : IsAlgebraic (Algebra.adjoin (starField K) {fixC t}) (germ y) :=
    IntermediateField.isAlgebraic_adjoin_iff.mp (mem_ac.mp hy)
  obtain ⟨d, a, ⟨j,hj⟩, hz⟩ := extract hh
  choose D p hp he using (fun i => polynomial_slice (a i).2)
  let c := fun i n => (p i n).aeval t
  have hc (i) : germ (c i) = (a i : HField) := he i
  have hv : ∑ i, germ (c i) * germ y ^ i.val = 0 := by
    simp_rw [hc]
    exact hz
  have hn : ∃ i, germ (c i) ≠ 0 :=
    ⟨j, fun h => hj (Subtype.ext ((hc j).symm.trans h))⟩
  refine ⟨max d (Finset.univ.sup D), ?_⟩
  filter_upwards [germ_array_zero hn hv] with n h
  refine ⟨d, le_max_left _ _, fun i => p i n, ?_, h.1, h.2⟩
  exact fun i => (hp i n).trans ((Finset.le_sup (f := D)
    (Finset.mem_univ i)).trans (le_max_right _ _))

end SEAC.Func
