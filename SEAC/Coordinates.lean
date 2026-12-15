import SEAC.Regular
import SEAC.Specialize
import EAC21.Rotund
import EAC21.Pole

/-!
# Simultaneous additive and multiplicative projections

The point is written (z, w). In EAC21 polynomials the left variables
represent w and the right variables represent z.
-/

noncomputable section
namespace SEAC.Geo
open EAC21 MvPolynomial

variable {ι κ : Type} {F : Type} [Field F] [Algebra ℂ F]
variable {V : Set (Ambient ι)} {x : ι ⊕ ι → F}

theorem Good.transcendental {a : F} {g : Ambient ι → ℂ}
    (h : Good V coords x a g) (hx : Realizes (coords '' V) x)
    (hg : ∀ c : ℂ, ∃ p ∈ V, g p ≠ c) : Transcendental ℂ a := by
  apply EAC21.Place.transcendental_of_nonconstant
  intro c hc
  obtain ⟨p,hp,hne⟩ := hg c
  have he := ((h.add (Good.scalar (-c))).zero_iff hx).mp (by rw [hc,map_neg,add_neg_cancel]) p hp
  exact hne (sub_eq_zero.mp he)

theorem transcendental_emb {K : Base ℂ} {f : F →+* ℂ}
    (h : ∀ c ∈ K, f (algebraMap ℂ F c) = c) {a : F} (ha : Transcendental ℂ a) :
    Transcendental K (f a) := by
  have hl := le_constants h
  let e := (f.comp (algebraMap ℂ F)).toRatAlgHom.equivFieldRange
  have ht : Transcendental (constants f) (f a) :=
    (transcendental_ringHom_iff_of_comp_eq e f f.injective (by ext; rfl)).mpr ha
  let : Algebra K (constants f) := (IntermediateField.inclusion hl).toAlgebra
  have : IsScalarTower K (constants f) ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact ht.restrictScalars (show Function.Injective (algebraMap K (constants f))
    from (IntermediateField.inclusion hl).injective)

def decode (z : ι ⊕ ι → ℂ) : Ambient ι := (z ∘ Sum.inr, z ∘ Sum.inl)

@[simp] theorem encode_decode (z : ι ⊕ ι → ℂ) : coords (decode z) = z := by
  funext i
  cases i <;> rfl

@[simp] theorem decode_encode (p : Ambient ι) : decode (coords p) = p := rfl

theorem in_locus {z : ι ⊕ ι → ℂ}
    (hc : ClosedIn V (Set.univ ×ˢ torus ι)) (hw : ∀ i, z (.inl i) ≠ 0)
    (hz : z ∈ ZarClosure (coords '' V)) : decode z ∈ V := by
  refine hc.2 _ ⟨Set.mem_univ _, hw⟩ fun P hp => ?_
  unfold polyAt
  rw [encode_decode, ← aeval_eq_eval]
  exact hz P (mem_poly_ideal.mpr (Set.forall_mem_image.mpr hp))

theorem mul_ne (hx : Realizes (coords '' V) x)
    (hne : V.Nonempty) (hy : ∀ p ∈ V, p.2 ∈ torus ι) (i : ι) : x (.inl i) ≠ 0 := by
  obtain ⟨p,hp⟩ := hne
  exact fun h => hy p hp i (((Good.coord _).zero_iff hx).mp h p hp)

section Rows

variable [Fintype ι]

def linearRow (m : ι → ℤ) (x : ι ⊕ ι → F) : F :=
  ∑ i, (m i : F) * x (.inr i)

def powerRow (m : ι → ℤ) (x : ι ⊕ ι → F) : F :=
  ∏ i, x (.inl i) ^ m i

def imageTuple (M : κ → ι → ℤ) (x : ι ⊕ ι → F) : κ ⊕ κ → F :=
  Sum.elim (fun j => powerRow (M j) x) (fun j => linearRow (M j) x)

theorem good_linear (m : ι → ℤ) :
    Good V coords x (linearRow m x) (fun p => addRow m p.1) := by
  refine Good.sum (V := V) (e := coords) (x := x)
    (f := fun i => (m i : F) * x (.inr i))
    (g := fun i (p : Ambient ι) => (m i : ℂ) * p.1 i) (fun i => ?_) Finset.univ
  have h := (Good.scalar (V := V) (e := coords) (x := x) (m i : ℂ)).mul
    (Good.coord (Sum.inr i))
  rw [map_intCast] at h
  exact h

theorem good_power (hx : ∀ i, x (.inl i) ≠ 0) (hy : ∀ p ∈ V, p.2 ∈ torus ι)
    (m : ι → ℤ) :
    Good V coords x (powerRow m x) (fun p => charRow m p.2) :=
  Good.prod (V := V) (e := coords) (x := x)
    (f := fun i => x (.inl i) ^ m i)
    (g := fun i (p : Ambient ι) => p.2 i ^ m i)
    (fun i => (Good.coord (V := V) (e := coords) (x := x) (Sum.inl i)).zpow
      (hx i) (fun p hp => hy p hp i) (m i)) Finset.univ

theorem realize_image (h : Realizes (coords '' V) x)
    (hx : ∀ i, x (.inl i) ≠ 0) (hy : ∀ p ∈ V, p.2 ∈ torus ι) (M : κ → ι → ℤ) :
    Realizes (coords '' (integerImage M '' V)) (imageTuple M x) := by
  rw [Set.image_image]
  apply Good.project _ h
  rintro (j|j)
  · exact good_power hx hy (M j)
  · exact good_linear (M j)

omit [Algebra ℂ F]

theorem map_linear (f : F →+* ℂ) (m : ι → ℤ) :
    f (linearRow m x) = addRow m (decode (f ∘ x)).1 := by
  simp [linearRow, addRow, decode, map_sum]

theorem map_power (f : F →+* ℂ) (m : ι → ℤ) :
    f (powerRow m x) = charRow m (decode (f ∘ x)).2 := by
  simp [powerRow, charRow, decode, map_prod]

theorem map_image (f : F →+* ℂ) (M : κ → ι → ℤ) :
    f ∘ imageTuple M x = coords (integerImage M (decode (f ∘ x))) := by
  funext j
  rcases j with j | j
  · exact map_power f (M j)
  · exact map_linear f (M j)

end Rows
end SEAC.Geo
