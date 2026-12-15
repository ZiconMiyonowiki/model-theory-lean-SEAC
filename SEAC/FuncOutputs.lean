import SEAC.FuncHeight

/-! Descending one algebraic element to a controlled integer polynomial. -/

open Polynomial
noncomputable section
namespace SEAC.Func

open Filter

/-- A nonzero integer equation of uniformly bounded degree and
polynomially controlled coefficient size. -/
def Controlled (H D : ℕ) (x : ℂ) : Prop :=
  ∃ f : ℤ[X], f ≠ 0 ∧ f.natDegree ≤ D ∧
    (∀ j, (f.coeff j).natAbs ≤ (H+2)^D) ∧ f.aeval x = 0

lemma Controlled.mono {H D E : ℕ} {x : ℂ} (hx : Controlled H D x) (h : D ≤ E) :
    Controlled H E x := by
  obtain ⟨p,hp,hd,hb,he⟩ := hx
  exact ⟨p,hp,hd.trans h,fun j => (hb j).trans (Nat.pow_le_pow_right (by omega) h),he⟩

lemma array_controlled {H D d : ℕ} {a : Fin d → ℤ} {x : ℂ} (hd : d ≤ D)
    (hb : ∀ i, (a i).natAbs ≤ (H+2)^D) (hn : ∃ i, (a i : ℂ) ≠ 0)
    (hz : ∑ i, (a i : ℂ) * x ^ i.val = 0) : Controlled H D x := by
  obtain ⟨i,hi⟩ := hn
  refine ⟨arrayPoly a, arrayPoly_ne_zero ⟨i, fun h => hi (by rw [h, Int.cast_zero])⟩,
    (arrayPoly_degree a).trans hd, ?_, ?_⟩
  · intro j
    by_cases hj : j < d
    · exact (arrayPoly_coeff a ⟨j,hj⟩).symm ▸ hb ⟨j,hj⟩
    rw [arrayPoly_coeff_of_le a (Nat.le_of_not_gt hj)]
    simp
  · rw [aeval_arrayPoly]
    exact hz

lemma descend {H : ℕ → ℕ} {x : ℕ → ℂ} (hx : germ x ∈ ac (heightField H)) :
    ∃ D, ∀ᶠ n in hyperfilter ℕ, Controlled (H n) D (x n) := by
  have halg : IsAlgebraic (heightRing H) (germ x) := clear_subring hx
  obtain ⟨d, a, ⟨j,hj⟩, hz⟩ := extract halg
  choose D b he hb using (fun i => (a i).2 : ∀ i, ∃ D : ℕ, ∃ b : ℕ → ℤ,
    germ (fun n => (b n : ℂ)) = a i ∧
      ∀ᶠ n in hyperfilter ℕ, (b n).natAbs ≤ (H n + 2) ^ D)
  let c := fun i n => (b i n : ℂ)
  have hc (i) : germ (c i) = (a i : HField) := he i
  have hv : ∑ i, germ (c i) * germ x ^ i.val = 0 := by
    simp_rw [hc]
    exact hz
  have hn : ∃ i, germ (c i) ≠ 0 :=
    ⟨j, fun h => hj (Subtype.ext ((hc j).symm.trans h))⟩
  refine ⟨max d (Finset.univ.sup D), ?_⟩
  filter_upwards [germ_array_zero hn hv, eventually_all.mpr hb] with n h hB
  refine array_controlled (a := fun i => b i n) (le_max_left _ _) ?_ h.1 h.2
  exact fun i => (hB i).trans (Nat.pow_le_pow_right (by omega)
    ((Finset.le_sup (f := D) (Finset.mem_univ i)).trans (le_max_right _ _)))

end SEAC.Func
