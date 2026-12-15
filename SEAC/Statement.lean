import SEAC.Projection

/-!
# Strong exponential-algebraic closedness with finite parameters

`Strong V a` asks for an actual point (z, a exp z), generic over *every*
prescribed field of finite transcendence degree containing fixed data.
`Strong.finite` permits arbitrary finite sets, with no data convention.
-/

noncomputable section
namespace SEAC
open EAC21 Geo MvPolynomial Cardinal

variable {n : ℕ} {V : Set (Ambient (Fin n))} {a : Aff (Fin n)}

def HasGeneric (V : Set (Ambient (Fin n))) (a : Aff (Fin n)) (K : Base ℂ) : Prop :=
  ∃ z, graph (expMap a) z ∈ V ∧ GenericAt V K (graph (expMap a) z) ∧
    Measures (pointDim V) (td K (Set.range z ∪ Set.range (expMap a z)))

def Strong (V : Set (Ambient (Fin n))) (a : Aff (Fin n)) : Prop :=
  ∃ S : Set ℂ, S.Finite ∧ Set.range a ⊆ S ∧
    (∀ (σ : ℂ ≃+* ℂ), (∀ c ∈ S, σ c = c) → ∀ p ∈ V, (σ ∘ p.1, σ ∘ p.2) ∈ V) ∧
    ∀ K : Base ℂ, Algebra.trdeg ℚ K < ℵ₀ → S ⊆ K → HasGeneric V a K

/-- Every finite set can be prescribed, even when it omits defining data. -/
theorem Strong.finite (h : Strong V a) (T : Set ℂ) (ht : T.Finite) :
    ∃ z, graph (expMap a) z ∈ V ∧ GenericAt V (IntermediateField.adjoin ℚ T)
      (graph (expMap a) z) ∧ ∃ d : ℕ, pointDim V = d ∧ (d : Cardinal) ≤
      td (IntermediateField.adjoin ℚ T) (Set.range z ∪ Set.range (expMap a z)) := by
  obtain ⟨S, hs, _, _, H⟩ := h
  let K := IntermediateField.adjoin ℚ (S ∪ T)
  have hfg : K.FG := ⟨(hs.union ht).toFinset, by rw [Set.Finite.coe_toFinset]⟩
  have := IntermediateField.essFiniteType_iff.mpr hfg
  have hsub : IntermediateField.adjoin ℚ T ≤ K :=
    IntermediateField.adjoin_le_iff.mpr
      (Set.subset_union_right.trans (IntermediateField.subset_adjoin _ _))
  obtain ⟨z,hz,hg,d,hd,he⟩ := H K (trdeg_lt_aleph0 ℚ K)
    (Set.subset_union_left.trans (IntermediateField.subset_adjoin _ _))
  exact ⟨z,hz, fun P hp => hg P (fun c hc => hsub (hp hc)), d,hd,
    he.symm.le.trans (td_anti hsub _)⟩

/-- The finite parameter theorem implies Zariski density. -/
theorem Strong.dense (h : Strong V a) :
    ZariskiDenseIn {p ∈ V | p.2 = expMap a p.1} V := by
  rw [zariskiDense_iff (show {p ∈ V | p.2 = expMap a p.1} ⊆ V from fun _ hp => hp.1)]
  rintro P ⟨q,hq,hne⟩
  obtain ⟨z,hz,hg,_⟩ := h.finite P.coeffs P.coeffs.finite_toSet
  refine ⟨graph (expMap a) z, ⟨hz,rfl⟩, fun he => hne ?_⟩
  exact (hg P (IntermediateField.subset_adjoin _ _)).mp he q hq

def OrbitSolution (K : Base ℂ) (p : Ambient (Fin n)) (a : Aff (Fin n)) : Prop :=
  ∃ σ : ℂ ≃+* ℂ, (∀ c ∈ K, σ c = c) ∧ ∀ i, σ (p.2 i) = a i * Complex.exp (σ (p.1 i))

theorem coord_action {ι : Type} (σ : ℂ ≃+* ℂ) (p : Ambient ι) :
    coords (σ ∘ p.1, σ ∘ p.2) = σ ∘ coords p := by
  funext i; cases i <;> rfl

theorem td_action {ι : Type} {K : Base ℂ} (σ : ℂ ≃+* ℂ) (hs : ∀ c ∈ K, σ c = c)
    (x : ι → ℂ) : td K (Set.range (σ ∘ x)) = td K (Set.range x) := by
  refine td_congr (x := σ ∘ x) (y := x) ?_
  intro α i
  exact algebraicIndependent_ringHom_iff_of_comp_eq (RingEquiv.refl K) σ σ.injective
    (by ext c; exact (hs c c.2).symm)

theorem strong_of_orbit (hv : EACOMA.Admissible V)
    (solve : ∀ (K : Base ℂ), Algebra.trdeg ℚ K < ℵ₀ → Set.range a ⊆ K →
      ∀ p, Computes V K p → OrbitSolution K p a) :
    Strong V a := by
  obtain ⟨S, hs, H⟩ := computes hv
  obtain ⟨T, ht, J⟩ := field_of_definition (coords '' V)
  have horbit (σ : ℂ ≃+* ℂ) (hσ : ∀ c ∈ T, σ c = c) (p : Ambient (Fin n)) (hp : p ∈ V) :
      (σ ∘ p.1, σ ∘ p.2) ∈ V := by
    have hj := J σ.toRingHom hσ _ (Set.mem_image_of_mem coords hp)
    exact in_locus hv.closed (z := σ.toRingHom ∘ coords p)
      (fun i => (map_ne_zero_iff σ σ.injective).mpr ((hv.closed.1 hp).2 i)) hj
  refine ⟨S ∪ T ∪ Set.range a, (hs.union ht).union (Set.finite_range _), Set.subset_union_right,
    (fun σ hσ => horbit σ (fun c hc => hσ c (.inl (.inr hc)))), ?_⟩
  intro K hk hK
  obtain ⟨p,hp⟩ := H K hk (fun c hc => hK (.inl (.inl hc)))
  obtain ⟨σ,hσ,he⟩ := solve K hk (fun c hc => hK (.inr hc)) p hp
  have e : graph (expMap a) (σ ∘ p.1) = (σ ∘ p.1, σ ∘ p.2) :=
    Prod.ext rfl (funext fun i => (he i).symm)
  refine ⟨σ ∘ p.1, ?_, ?_, ?_⟩
  · rw [e]
    exact horbit σ (fun c hc => hσ c (hK (.inl (.inr hc)))) p hp.point
  · rw [e]
    intro P hP
    rw [polyAt, coord_action]
    change eval (σ.toRingHom ∘ coords p) P = 0 ↔ _
    rw [fixed_eval σ.toRingHom hσ _ hP, map_eq_zero_iff _ σ.toRingHom.injective]
    exact hp.genericAt P hP
  · change Measures (pointDim V)
      (td K (Set.range (graph (expMap a) (σ ∘ p.1)).1 ∪
        Set.range (graph (expMap a) (σ ∘ p.1)).2))
    rw [← coords_range, e, coord_action, td_action σ hσ]
    exact hp.dimension

end SEAC
