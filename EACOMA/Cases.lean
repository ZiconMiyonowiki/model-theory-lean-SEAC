import EACOMA.Goal
import EAC21.Main

/-! The relative hypersurface case follows from the existing local Article 21 proof. -/

noncomputable section
namespace EACOMA
open EAC21 MvPolynomial

variable {n : ℕ} {V : Set (Ambient (Fin n))}

/-- The base used to invoke Article 21 is the Zariski closure of the additive projection. -/
def base (V : Set (Ambient (Fin n))) : Set (Aff (Fin n)) := ZarClosure (Prod.fst '' V)

def baseDim (V : Set (Ambient (Fin n))) := ringKrullDim (BaseRing (base V))

/-- Exactly the dimension assumptions passed to Article 21. -/
def Covered (V : Set (Ambient (Fin n))) : Prop :=
  0 < baseDim V ∧ baseDim V + n ≤ pointDim V + 1

theorem Admissible.base_prime (h : Admissible V) : (vanishingIdeal ℂ (base V)).IsPrime := by
  let f : MvPolynomial (Fin n) ℂ →+* AmbientPoly (Fin n) :=
    (rename (R := ℂ) (Sum.inr : Fin n → Fin n ⊕ Fin n)).toRingHom
  have hp := irreduciblePoints_iff.mp h.irreducible
  have he : vanishingIdeal ℂ (Prod.fst '' V) =
      Ideal.comap f (vanishingIdeal ℂ (coords '' V)) := by
    ext P
    rw [Ideal.mem_comap, mem_poly_ideal, mem_poly_ideal]
    simp only [Set.forall_mem_image]
    refine forall_congr' fun p => forall_congr' fun _ => ?_
    change eval p.1 P = 0 ↔ polyAt (rename Sum.inr P) p = 0
    rw [base_test]
  rw [base,ideal_zarClosure,he]
  exact hp.comap f

theorem Admissible.hypotheses (h : Admissible V) (hc : Covered V) :
    Hypotheses (base V) V := by
  have hcl : ClosedIn V (base V ×ˢ torus (Fin n)) := by
    refine ⟨fun p hp => ⟨subset_zarClosure _ (Set.mem_image_of_mem _ hp), (h.closed.1 hp).2⟩, ?_⟩
    exact fun p hp => h.closed.2 p ⟨Set.mem_univ _,hp.2⟩
  have hp := irreduciblePoints_iff.mp h.irreducible
  have hpr := (relative_prime_iff hcl.1).mpr hp
  refine ⟨?_, h.base_prime, hc.1, ?_, hcl, hpr, fun _ hp => hp, h.mul, ?_⟩
  · change ZarClosure (ZarClosure (Prod.fst '' V)) ⊆ ZarClosure (Prod.fst '' V)
    rw [zarClosure_idem]
  · intro m hm c
    obtain ⟨z,hz,he⟩ := h.add m hm c
    exact ⟨z,subset_zarClosure _ hz,he⟩
  · exact codim_of_dimensions hcl.1 hp (by rw [Fintype.card_fin]; exact hc.2)

theorem of_covered (h : Admissible V) (hc : Covered V) : HasPoint V := by
  have hg := transverse_density (h.hypotheses hc)
  obtain ⟨p,hp⟩ := h.nonempty
  obtain ⟨z,hz,_⟩ := conclusion_iff_test.mp hg 1 (fun _ => one_ne_zero) 1
    ⟨p,hp, by simp [polyAt]⟩
  exact ⟨z,hz.mem⟩

theorem of_curve (h : Admissible V) (hd : baseDim V = 1) : HasPoint V := by
  apply of_covered h
  have hr := h.rank.dimension
  rw [Fintype.card_fin] at hr
  exact ⟨by rw [hd]; exact zero_lt_one, by rw [hd,add_comm]; exact add_le_add_left hr _⟩

/-- Residual goal after applying the local relative hypersurface theorem. -/
def Remaining : Prop :=
  ∀ n : ℕ, 0 < n → ∀ V : Set (Ambient (Fin n)), Admissible V → ¬ Covered V → HasPoint V

theorem target_iff_remaining : Target ↔ Remaining := by
  rw [target_iff_geometric]
  constructor
  · exact fun h n hn V hv _ => h n hn V hv
  · intro h n hn V hv
    by_cases hc : Covered V
    · exact of_covered hv hc
    · exact h n hn V hv hc

end EACOMA
end
