import SEAC.Coordinates
import EACOMA.Goal

/-!
# One point computing all projection dimensions

The exceptional sets for the integral maps need not be intersected one by
one. A single equality of ranks gives all the projection equalities.
-/

noncomputable section
namespace SEAC.Geo
open EAC21 MvPolynomial Cardinal
open scoped ENat

variable {ι κ : Type} {K : Base ℂ} {p : Ambient ι}

def Measures (d : WithBot ℕ∞) (r : Cardinal) : Prop :=
  ∃ h : ℕ, d = h ∧ r = h

theorem coords_range (p : Ambient ι) :
    Set.range (coords p) = Set.range p.1 ∪ Set.range p.2 := by
  ext a
  constructor
  · rintro ⟨i | i, rfl⟩
    · exact .inr ⟨i,rfl⟩
    · exact .inl ⟨i,rfl⟩
  rintro (⟨i,rfl⟩ | ⟨i,rfl⟩)
  · exact ⟨.inr i,rfl⟩
  · exact ⟨.inl i,rfl⟩

theorem left_mem (K : Base ℂ) (p : Ambient ι) :
    Set.range p.1 ⊆ extend K (Set.range (coords p)) := by
  rw [coords_range]
  exact Set.subset_union_left.trans (subset_extend _ _)

theorem right_mem (K : Base ℂ) (p : Ambient ι) :
    Set.range p.2 ⊆ extend K (Set.range (coords p)) := by
  rw [coords_range]
  exact Set.subset_union_right.trans (subset_extend _ _)

theorem image_mem [Fintype ι] (K : Base ℂ) (p : Ambient ι) (M : κ → ι → ℤ) :
    Set.range (coords (integerImage M p)) ⊆ extend K (Set.range (coords p)) := by
  let L := extend K (Set.range (coords p))
  rintro _ ⟨j | j,rfl⟩
  · exact L.prod_mem fun i _ => L.toSubfield.zpow_mem (right_mem K p ⟨i,rfl⟩) _
  · exact L.sum_mem fun i _ => L.mul_mem (L.intCast_mem _) (left_mem K p ⟨i,rfl⟩)

/-- All polynomial relations over the prescribed parameters at once. -/
def GenericAt (V : Set (Ambient ι)) (K : Base ℂ) (p : Ambient ι) : Prop :=
  ∀ P : AmbientPoly ι, (P.coeffs : Set ℂ) ⊆ K →
    (polyAt P p = 0 ↔ ∀ q ∈ V, polyAt P q = 0)

theorem genericAt_emb {F : Type} [Field F] [Algebra ℂ F] {V : Set (Ambient ι)}
    {x : ι ⊕ ι → F} (hx : Realizes (coords '' V) x)
    {f : F →+* ℂ} (h : ∀ c ∈ K, f (algebraMap ℂ F c) = c) :
    GenericAt V K (decode (f ∘ x)) := by
  intro P hp
  let φ := f.comp (algebraMap ℂ F)
  have he : MvPolynomial.map φ P = P := by
    ext d
    rw [coeff_map]
    by_cases h0 : P.coeff d = 0
    · rw [h0,map_zero]
    exact h _ (hp (by exact Finset.mem_image.mpr ⟨d,mem_support_iff.mpr h0,rfl⟩))
  have ee : f (aeval x P) = eval (f ∘ x) P := by
    rw [aeval_def,eval₂_comp_left, ← eval_map]
    exact congrArg (eval (f ∘ x)) he
  unfold polyAt
  rw [encode_decode, ← ee, map_eq_zero_iff _ f.injective, hx, Set.forall_mem_image]

variable {n : ℕ} {V : Set (Ambient (Fin n))}

structure Computes (V : Set (Ambient (Fin n))) (K : Base ℂ) (p : Ambient (Fin n)) : Prop where
  point : p ∈ V
  genericAt : GenericAt V K p
  free_add : ∀ m : Fin n → ℤ, m ≠ 0 → Transcendental K (addRow m p.1)
  free_mul : ∀ m : Fin n → ℤ, m ≠ 0 → Transcendental K (charRow m p.2)
  dimension : Measures (pointDim V) (td K (Set.range (coords p)))
  additive : Measures (ringKrullDim (BaseRing (Prod.fst '' V))) (td K (Set.range p.1))
  images : ∀ (κ : Type) [Fintype κ] (M : κ → Fin n → ℤ),
    Measures (pointDim (integerImage M '' V)) (td K (Set.range (coords (integerImage M p))))

set_option maxHeartbeats 650000 in
theorem computes (hv : EACOMA.Admissible V) :
    ∃ S : Set ℂ, S.Finite ∧ ∀ K : Base ℂ, Algebra.trdeg ℚ K < ℵ₀ → S ⊆ K →
      ∃ p, Computes V K p := by
  obtain ⟨F, hF, hA, x, ht, hx⟩ := function_point hv.irreducible
  obtain ⟨S,hs,H⟩ := hx.specialize ht
  refine ⟨S,hs,?_⟩
  intro K hk hS
  obtain ⟨f,hf,hz,htd⟩ := H K hk hS
  have hy : ∀ q ∈ V, q.2 ∈ torus (Fin n) := fun q hq => (hv.closed.1 hq).2
  have h0 := mul_ne hx hv.nonempty hy
  let p := decode (f ∘ x)
  have hp : p ∈ V := in_locus hv.closed
    (fun i => (map_ne_zero_iff _ f.injective).mpr (h0 i)) hz
  have he : coords p = f ∘ x := encode_decode _
  have hp' : f ∘ x ∈ coords '' V := ⟨p,hp,he⟩
  have eq (T : Set ℂ) (ht : T ⊆ extend K (Set.range (coords p))) :
      td K T = td (constants f) T := htd hp' T (he ▸ ht)
  refine ⟨p,hp,genericAt_emb hx hf,?_,?_,?_,?_,?_⟩
  · intro m hm
    change Transcendental K (addRow m (decode (f ∘ x)).1)
    rw [← map_linear f m]
    apply transcendental_emb hf
    refine (good_linear m).transcendental hx ?_
    intro c
    obtain ⟨_,⟨q,hq,rfl⟩,hneq⟩ := hv.add m hm c
    exact ⟨q,hq,hneq⟩
  · intro m hm
    change Transcendental K (charRow m (decode (f ∘ x)).2)
    rw [← map_power f m]
    exact transcendental_emb hf ((good_power h0 hy m).transcendental hx (hv.mul m hm))
  · rw [eq _ (subset_extend _ _), he, constants_td]
    exact hx.dimension
  · have hq : Realizes (Prod.fst '' V) (x ∘ Sum.inr) :=
      Good.project (g := Prod.fst) (fun i => Good.coord (V := V) (e := coords) (x := x) (Sum.inr i)) hx
    have ha : p.1 = f ∘ (x ∘ Sum.inr) := rfl
    rw [eq _ (left_mem _ _), ha, constants_td]
    exact hq.dimension
  · intro κ _ M
    have ha : coords (integerImage M p) = f ∘ imageTuple M x := (map_image f M).symm
    rw [eq _ (image_mem _ _ _), ha, constants_td]
    exact (realize_image hx h0 hy M).dimension

end SEAC.Geo
