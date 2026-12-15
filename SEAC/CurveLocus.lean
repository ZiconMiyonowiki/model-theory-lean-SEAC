import SEAC.CurveProduct
import SEAC.CurveRealizes
import SEAC.Candidates
import EAC21.Geometric

/-!
# Additive-first equations on a proper relative hypersurface

Only the algebraic coordinate switch in `Geo.liftEqn` is needed.
-/

noncomputable section
namespace SEAC.Curve
open Set EAC21 MvPolynomial SEAC.Geo
open scoped Classical

variable {ι : Type} [Fintype ι] {K : Flag.Base} {X Y : ι → ℂ}

theorem curve_locus (hy : ∀ i, Y i ≠ 0) (hf : Flag.Free K X Y)
    (hd : Flag.dim K X Y ⊤ = Fintype.card ι) (ha : Flag.adim K X = 1) :
    ∃ B : Set (Aff ι), ∃ V : Set (Ambient ι), Geometric B V ∧ V ≠ B ×ˢ torus ι ∧
      ringKrullDim (BaseRing B) = 1 ∧ pointDim V = Fintype.card ι ∧
      ∀ P : Eqn K ι, aeval (Sum.elim X Y) P = 0 ↔
        ∀ q ∈ V, aeval (Sum.elim q.1 q.2) P = 0 := by
  obtain ⟨F,hF,hA,f,hf',hdeg⟩ := fresh_degrees K (coords (X,Y))
  let x := f ∘ coords (X,Y)
  let V := locus x
  let B := ZarClosure (Prod.fst '' V)
  have h0 (i : ι) : x (Sum.inl i) ≠ 0 := (map_ne_zero_iff f f.injective).mpr (hy i)
  have hr : Fresh K X Y f := hdeg
  have hx : Realizes (coords '' V) x := realizes_locus h0
  have hv (p : Ambient ι) (h : p ∈ V) : p.2 ∈ torus ι := h.1
  obtain ⟨hi,hm⟩ := fresh_free hr hx hy hv hf
  obtain ⟨hvd,hbd⟩ := fresh_dimensions hr hx hd ha
  have hb : IrreduciblePoints B := by
    rw [irreduciblePoints_iff,show B = ZarClosure (Prod.fst '' V) from rfl,ideal_zarClosure]
    exact realizes_prime (realizes_first hx)
  have hc : ClosedIn V (B ×ˢ torus ι) := by
    refine ⟨fun p hp => ⟨subset_zarClosure _ ⟨p,hp,rfl⟩,hv _ hp⟩,?_⟩
    exact fun p hp => (locus_closed x).2 p ⟨mem_univ _,hp.2⟩
  refine ⟨B,V,?_,not_product hbd hvd,hbd,hvd,lift_locus hf' (p := (X,Y)) hy⟩
  refine ⟨locallyClosed_of_closed (zarClosure_idem _).le,hb,?_,hi,hc,
    irreduciblePoints_iff.mpr (locus_prime h0),Subset.refl _,hm,?_⟩
  · rw [hbd]
    exact zero_lt_one
  · rw [hbd,hvd,add_comm]

theorem candidate_on_locus (hy : ∀ i, Y i ≠ 0) (hf : Flag.Free K X Y)
    (hd : Flag.dim K X Y ⊤ = Fintype.card ι) (ha : Flag.adim K X = 1)
    {P : Eqn K ι} (hp : aeval (Sum.elim X Y) P ≠ 0) :
    ∃ B : Set (Aff ι), ∃ V Z : Set (Ambient ι), Geometric B V ∧ V ≠ B ×ˢ torus ι ∧
      ClosedIn Z V ∧ Z ⊂ V ∧
      ∀ z, graph (expMap 1) z ∈ V → graph (expMap 1) z ∉ Z → Candidate X Y P z := by
  obtain ⟨B,V,h,hpr,_,_,he⟩ := curve_locus hy hf hd ha
  let Z := {q ∈ V | polyAt (liftEqn P) q = 0}
  have hsub : Z ⊆ V := fun _ hq => hq.1
  refine ⟨B,V,Z,h,hpr,⟨hsub,fun _ hq hall => ⟨hq,hall _ (fun _ h' => h'.2)⟩⟩,
    ⟨hsub,?_⟩,?_⟩
  · intro hv
    exact hp ((he _).mpr fun q hq => by rw [← liftEqn_eval]; exact (hv hq).2)
  · intro z hz hn
    have hm : graph (expMap 1) z = (z,Complex.exp ∘ z) :=
      Prod.ext rfl (funext fun i => one_mul _)
    rw [hm] at hz hn
    refine ⟨fun Q hQ => (he Q).mp hQ (z,Complex.exp ∘ z) hz,fun h0 => hn ⟨hz,?_⟩⟩
    rw [liftEqn_eval]
    exact h0

end SEAC.Curve
