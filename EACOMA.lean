import EACOMA.Cases

/-!
# Zilber EAC — local formal target

`EACOMA.Target` is the unproved OMA statement.
`EACOMA.target_iff_geometric` transports it to EAC21's definitions.
`EACOMA.target_iff_remaining` discharges the cases covered by Article 21.
-/

noncomputable section
namespace EACOMA
open CheckEAC EAC21 OMA.S_wpc_exponential_closedness
variable {n : ℕ}

/-- The relative zero locus, expressed in EAC21 coordinates. -/
def locus (I : Ideal (PolyRing n)) : Set (Ambient (Fin n)) :=
  {p | pack n p ∈ points I}

theorem pack_locus (I : Ideal (PolyRing n)) :
    pack n '' locus I = points I := by
  ext q
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact hp
  · intro hq
    refine ⟨(pack n).symm q, ?_, (pack n).apply_symm_apply q⟩
    change pack n ((pack n).symm q) ∈ points I
    rwa [Equiv.apply_symm_apply]

/-- Per-instance translation. The input hypotheses are the exact five conditions in OMA. -/
theorem admissible_of_ideal {I : Ideal (PolyRing n)} (hi : I.IsPrime) (hy : Y n ∉ I)
    (ha : IsAdditivelyFree I) (hm : IsMultiplicativelyFree I) (hr : IsRotund I) :
    Admissible (locus I) := by
  have he := van_points I hi hy
  have hn : (locus I).Nonempty := by
    have hh := nonempty_points I hi hy
    rw [← pack_locus I] at hh
    obtain ⟨_,p,hp,_⟩ := hh
    exact ⟨p,hp⟩
  constructor
  · apply (closed_pack _).mp
    rw [pack_locus,he]
  · apply (prime_pack _).mp
    rw [pack_locus,he]
    exact hi
  · apply (add_pack _).mp
    rw [pack_locus]
    exact (check_add I hi hy).mp ha
  · apply (mul_pack _).mp
    rw [pack_locus]
    exact (check_mul I hi hy).mp hm
  · apply (rotund_pack _ hn).mp
    rw [pack_locus]
    exact (check_rotund I hi hy).mp hr

theorem hasPoint_iff (I : Ideal (PolyRing n)) :
    HasPoint (locus I) ↔ ∃ z : Fin n → ℂ,
      ∀ p ∈ I, MvPolynomial.eval (Sum.elim z (fun i => Complex.exp (z i))) p = 0 := by
  constructor
  · rintro ⟨z,hz⟩
    change pack n (graph (expMap 1) z) ∈ points I at hz
    rw [graph_pack] at hz
    exact ⟨z,hz.1⟩
  · rintro ⟨z,hz⟩
    refine ⟨z,?_⟩
    change pack n (graph (expMap 1) z) ∈ points I
    rw [graph_pack]
    exact ⟨hz,fun i => Complex.exp_ne_zero _⟩

/-- Direct OMA-form corollary of Article 21 under its dimension assumptions. -/
theorem ideal_of_covered {I : Ideal (PolyRing n)} (hi : I.IsPrime) (hy : Y n ∉ I)
    (ha : IsAdditivelyFree I) (hm : IsMultiplicativelyFree I) (hr : IsRotund I)
    (hc : Covered (locus I)) :
    ∃ z : Fin n → ℂ, ∀ p ∈ I,
      MvPolynomial.eval (Sum.elim z (fun i => Complex.exp (z i))) p = 0 :=
  (hasPoint_iff I).mp (of_covered (admissible_of_ideal hi hy ha hm hr) hc)

end EACOMA
end
