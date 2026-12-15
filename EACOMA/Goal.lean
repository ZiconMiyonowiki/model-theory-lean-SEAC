import EACOMA.Geometry

/-! The local EAC21 geometry and the original OMA ideal statement have the same target. -/

noncomputable section
namespace EACOMA
open EAC21 MvPolynomial CheckEAC
variable {n : ℕ}

/-- All hypotheses of ordinary EAC. The base is the actual additive projection. -/
structure Admissible (V : Set (Ambient (Fin n))) : Prop where
  closed : ClosedIn V (Set.univ ×ˢ torus (Fin n))
  irreducible : IrreduciblePoints (coords '' V)
  add : AddFree (Prod.fst '' V)
  mul : MulFree V
  rank : Rotund V

theorem Admissible.nonempty {V : Set (Ambient (Fin n))} (h : Admissible V) :
    V.Nonempty := by
  obtain ⟨_,p,hp,_⟩ := h.irreducible.1
  exact ⟨p,hp⟩

def HasPoint (V : Set (Ambient (Fin n))) : Prop :=
  ∃ z, graph (expMap 1) z ∈ V

def GeometricEAC : Prop :=
  ∀ n : ℕ, 0 < n → ∀ V : Set (Ambient (Fin n)), Admissible V → HasPoint V

theorem graph_pack (z : Aff (Fin n)) : pack n (graph (expMap 1) z) = graphPt z := by
  funext i
  cases i with
  | inl j => rfl
  | inr j => exact one_mul _

theorem target_iff_geometric : Target ↔ GeometricEAC := by
  refine CheckEAC.audit.trans ?_
  constructor
  · intro h n hn V hv
    obtain ⟨z,hz⟩ := h n hn (pack n '' V) (hv.nonempty.image _)
      ((prime_pack V).mpr hv.irreducible) ((closed_pack V).mpr hv.closed)
      ((add_pack V).mpr hv.add) ((mul_pack V).mpr hv.mul)
      ((rotund_pack V hv.nonempty).mpr hv.rank)
    rw [← graph_pack] at hz
    exact ⟨z,(pack n).injective.mem_set_image.mp hz⟩
  · intro h n hn S
    let V := (pack n).symm '' S
    have he : pack n '' V = S := by
      ext x
      constructor
      · rintro ⟨_,⟨q,hq,rfl⟩,rfl⟩
        rwa [Equiv.apply_symm_apply]
      · intro hx
        exact ⟨_,Set.mem_image_of_mem _ hx, (pack n).apply_symm_apply x⟩
    rw [← he]
    intro hne hi hc ha hm hr
    have hV : V.Nonempty := by
      obtain ⟨_,x,hx,_⟩ := hne
      exact ⟨x,hx⟩
    obtain ⟨z,hz⟩ := h n hn V ⟨(closed_pack V).mp hc, (prime_pack V).mp hi,
      (add_pack V).mp ha, (mul_pack V).mp hm, (rotund_pack V hV).mp hr⟩
    exact ⟨z,_,hz,graph_pack z⟩

end EACOMA
end
