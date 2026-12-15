import SEAC.CurveField
import SEAC.AffineLift
import SEAC.FlagImage

/-!
# The torus locus of a parameter tuple preserves both freeness tests
-/

noncomputable section
namespace SEAC.Curve
open Set Cardinal IntermediateField EAC21 MvPolynomial
open SEAC.Geo
open scoped Classical

variable {ι : Type} {F : Type} [Field F] [Algebra ℂ F]
    {V : Set (Ambient ι)} {x : ι ⊕ ι → F} {a : F} {g : Ambient ι → ℂ}

theorem nonconstant (hx : Realizes (coords '' V) x) (hg : Good V coords x a g)
    (ha : ∀ c : ℂ, a ≠ algebraMap ℂ F c) : ∀ c : ℂ, ∃ p ∈ V, g p ≠ c := by
  intro c
  by_contra! h
  have he := ((hg.add (Good.scalar (-c))).zero_iff hx).mpr
    (fun p hp => by rw [h p hp,add_neg_cancel])
  rw [map_neg,← sub_eq_add_neg] at he
  exact ha c (sub_eq_zero.mp he)

theorem realizes_first (hx : Realizes (coords '' V) x) :
    Realizes (Prod.fst '' V) (x ∘ Sum.inr) :=
  Good.project (g := Prod.fst) (fun i => Good.coord
    (V := V) (e := coords) (x := x) (Sum.inr i)) hx

theorem realizes_prime {B : Set (Aff ι)} {u : ι → F} (h : Realizes B u) :
    (vanishingIdeal ℂ B).IsPrime := by
  have e : vanishingIdeal ℂ B = RingHom.ker (aeval (R := ℂ) u) := by
    ext P
    rw [mem_poly_ideal,RingHom.mem_ker,h]
  rw [e]
  exact RingHom.ker_isPrime _

variable [Fintype ι] {K : Flag.Base} {X Y : ι → ℂ} {f : ℂ →+* F}

def Fresh (K : Flag.Base) (X Y : ι → ℂ) (f : ℂ →+* F) : Prop :=
  ∀ S : Set ℂ, S ⊆ adjoin K (range (coords (X,Y))) →
    Ax.deg ℂ (f '' S) = Flag.td K S

theorem fresh_free (hr : Fresh K X Y f)
    (hx : Realizes (coords '' V) (f ∘ coords (X,Y)))
    (hy : ∀ i, Y i ≠ 0) (hv : ∀ p ∈ V, p.2 ∈ torus ι) (hf : Flag.Free K X Y) :
    AddFree (ZarClosure (Prod.fst '' V)) ∧ MulFree V := by
  let L := adjoin K (range (coords (X,Y)))
  have h0 (i : ι) : (f ∘ coords (X,Y)) (.inl i) ≠ 0 :=
    (map_ne_zero_iff f f.injective).mpr (hy i)
  constructor
  · intro m hm c
    have hr' : Flag.rowAdd X m ∈ L := Flag.rowAdd_mem (X := X) (L := L)
      (fun i => subset_adjoin K (range (coords (X,Y))) ⟨.inr i,rfl⟩) _
    have hn := transcendental_fresh (hf m hm).1 (hr _ (singleton_subset_iff.mpr hr'))
    have he : f (Flag.rowAdd X m) = linearRow m (f ∘ coords (X,Y)) := by
      simp [Flag.rowAdd,linearRow,coords]
    rw [he] at hn
    obtain ⟨p,hp,hp'⟩ := nonconstant hx (good_linear m) hn c
    exact ⟨p.1,subset_zarClosure _ ⟨p,hp,rfl⟩,hp'⟩
  · intro m hm
    have hr' : Flag.rowMul Y m ∈ L := Flag.rowMul_mem (Y := Y) (L := L)
      (fun i => subset_adjoin K (range (coords (X,Y))) ⟨.inl i,rfl⟩) _
    have hn := transcendental_fresh (hf m hm).2 (hr _ (singleton_subset_iff.mpr hr'))
    have he : f (Flag.rowMul Y m) = powerRow m (f ∘ coords (X,Y)) := by
      simp [Flag.rowMul,powerRow,coords]
    rw [he] at hn
    exact nonconstant hx (good_power h0 hv m) hn

theorem fresh_dimensions (hr : Fresh K X Y f)
    (hx : Realizes (coords '' V) (f ∘ coords (X,Y)))
    (hd : Flag.dim K X Y ⊤ = Fintype.card ι) (ha : Flag.adim K X = 1) :
    pointDim V = Fintype.card ι ∧ ringKrullDim (BaseRing (ZarClosure (Prod.fst '' V))) = 1 := by
  constructor
  · obtain ⟨n,hn,he⟩ := hx.dimension
    have h := hr _ (subset_adjoin _ _)
    rw [← range_comp,Ax.deg,he,coords_range] at h
    have hh : (n : Cardinal) = Fintype.card ι :=
      h.trans ((Flag.dim_top K X Y).symm.trans hd)
    have en : n = Fintype.card ι := by exact_mod_cast hh
    rw [en] at hn
    exact hn
  · obtain ⟨n,hn,he⟩ := (realizes_first hx).dimension
    have h := hr (range X) (by
      rintro _ ⟨i,rfl⟩
      exact subset_adjoin _ _ ⟨.inr i,rfl⟩)
    rw [← range_comp] at h
    have hh : (n : Cardinal) = 1 := he.symm.trans (h.trans ha)
    have en : n = 1 := by exact_mod_cast hh
    unfold BaseRing
    rw [ideal_zarClosure,hn,en,Nat.cast_one]

end SEAC.Curve
