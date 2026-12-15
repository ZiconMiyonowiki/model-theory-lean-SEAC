import EACOMA.Statement
import EAC21.Rotund
import EAC21.Zariski

/-! Transport between the OMA (x,y) coordinates and EAC21's (y,x) polynomial variables. -/

noncomputable section
namespace EACOMA
open EAC21 MvPolynomial CheckEAC OMA.S_wpc_exponential_closedness
variable {n : ℕ} {κ : Type}

/-- The original OMA question, with no placeholder proof. -/
abbrev Target : Prop := CheckEAC.IdealEAC

def pack (n : ℕ) : Ambient (Fin n) ≃ Pt n where
  toFun p := Sum.elim p.1 p.2
  invFun q := (fun i => q (.inl i), fun i => q (.inr i))
  left_inv _ := rfl
  right_inv q := by funext i; cases i <;> rfl

/-- Renaming simultaneously exchanges the two coordinate blocks and enumerates the rows. -/
def swapRows {k : ℕ} (e : Fin k ≃ κ) : (Fin k ⊕ Fin k) ≃ (κ ⊕ κ) :=
  (Equiv.sumComm _ _).trans (Equiv.sumCongr e e)

theorem change_variables {σ τ α : Type} (e : σ ≃ τ)
    (f : α → σ → ℂ) (g : α → τ → ℂ) (S : Set α)
    (h : ∀ p, g p ∘ e = f p) (P : MvPolynomial σ ℂ) :
    P ∈ vanishingIdeal ℂ (f '' S) ↔
      (renameEquiv ℂ e).toRingEquiv.toRingHom P ∈ vanishingIdeal ℂ (g '' S) := by
  change _ ↔ rename e P ∈ vanishingIdeal ℂ (g '' S)
  simp only [mem_poly_ideal, Set.forall_mem_image, eval_rename, h]

theorem prime_pack (V : Set (Ambient (Fin n))) :
    (vanishingIdeal ℂ (pack n '' V)).IsPrime ↔ IrreduciblePoints (coords '' V) := by
  rw [irreduciblePoints_iff]
  let e := swapRows (Equiv.refl (Fin n))
  have he (p : Ambient (Fin n)) : coords p ∘ e = pack n p := by
    funext j; cases j <;> rfl
  exact (prime_change (renameEquiv ℂ e).toRingEquiv.toRingHom (renameEquiv ℂ e).surjective
    (change_variables e (pack n) coords V he)).symm

theorem eval_swap (P : PolyRing n) (p : Ambient (Fin n)) :
    polyAt (rename (swapRows (Equiv.refl (Fin n))) P) p = eval (pack n p) P := by
  rw [polyAt, eval_rename]
  have h : coords p ∘ swapRows (Equiv.refl (Fin n)) = pack n p := by
    funext i; cases i <;> rfl
  rw [h]

theorem closed_pack (V : Set (Ambient (Fin n))) :
    points (vanishingIdeal ℂ (pack n '' V)) = pack n '' V ↔
      ClosedIn V (Set.univ ×ˢ torus (Fin n)) := by
  let e := swapRows (Equiv.refl (Fin n))
  constructor
  · intro h
    constructor
    · intro p hp
      have ht : pack n p ∈ points (vanishingIdeal ℂ (pack n '' V)) := by
        rw [h]; exact Set.mem_image_of_mem _ hp
      exact ⟨Set.mem_univ _, ht.2⟩
    · intro p hp hall
      have ht : pack n p ∈ points (vanishingIdeal ℂ (pack n '' V)) := by
        refine ⟨?_,hp.2⟩
        intro P hP
        rw [← eval_swap]
        apply hall
        intro q hq
        rw [eval_swap]
        exact mem_poly_ideal.mp hP _ (Set.mem_image_of_mem _ hq)
      rw [h] at ht
      exact (pack n).injective.mem_set_image.mp ht
  · intro h
    apply Set.Subset.antisymm
    · intro q hq
      obtain ⟨p,rfl⟩ := (pack n).surjective q
      apply Set.mem_image_of_mem
      refine h.2 p ⟨Set.mem_univ _,hq.2⟩ ?_
      intro P hP
      obtain ⟨Q,rfl⟩ := (renameEquiv ℂ e).surjective P
      change polyAt (rename (swapRows (Equiv.refl (Fin n))) Q) p = 0
      rw [eval_swap]
      apply hq.1
      rw [mem_poly_ideal]
      rintro _ ⟨t,ht,rfl⟩
      rw [← eval_swap]
      exact hP t ht
    · rintro _ ⟨p,hp,rfl⟩
      exact ⟨fun _ hf => mem_poly_ideal.mp hf _ (Set.mem_image_of_mem _ hp), (h.1 hp).2⟩

theorem add_pack (V : Set (Ambient (Fin n))) :
    addFree (pack n '' V) ↔ AddFree (Prod.fst '' V) := by
  constructor
  · intro h m hm c
    by_contra hn
    apply hm
    apply h m c
    rintro _ ⟨p,hp,rfl⟩
    by_contra he
    exact hn ⟨_, Set.mem_image_of_mem _ hp, he⟩
  · intro h m c hc
    by_contra hn
    obtain ⟨_, ⟨p,hp,rfl⟩,he⟩ := h m hn c
    exact he (hc _ (Set.mem_image_of_mem _ hp))

theorem mul_pack (V : Set (Ambient (Fin n))) :
    mulFree (pack n '' V) ↔ MulFree V := by
  constructor
  · intro h m hm c
    by_contra hn
    apply hm
    apply h m c
    rintro _ ⟨p,hp,rfl⟩
    by_contra he
    exact hn ⟨p,hp,he⟩
  · intro h m c hc
    by_contra hn
    obtain ⟨p,hp,he⟩ := h m hn c
    exact he (hc _ (Set.mem_image_of_mem _ hp))

theorem image_dim {k : ℕ} (e : Fin k ≃ κ) (m : κ → Fin n → ℤ)
    (V : Set (Ambient (Fin n))) :
    dimCl (imagePoint (Matrix.of (fun i j => m (e i) j)) '' (pack n '' V)) =
      pointDim (integerImage m '' V) := by
  let M : Matrix (Fin k) (Fin n) ℤ := Matrix.of (fun i j => m (e i) j)
  have hs (p : Ambient (Fin n)) :
      (coords ∘ integerImage m) p ∘ swapRows e = (imagePoint M ∘ pack n) p := by
    funext j; cases j <;> rfl
  have h₁ : imagePoint M '' (pack n '' V) = (imagePoint M ∘ pack n) '' V := by
    simp only [Set.image_image, Function.comp_def]
  have h₂ : coords '' (integerImage m '' V) = (coords ∘ integerImage m) '' V := by
    simp only [Set.image_image, Function.comp_def]
  refine (congrArg dimCl h₁).trans (Eq.trans ?_ (congrArg
    (fun S : Set (κ ⊕ κ → ℂ) => ringKrullDim (AmbientPoly κ ⧸ vanishingIdeal ℂ S)) h₂.symm))
  exact ringKrullDim_eq_of_ringEquiv (quotientChange
    (renameEquiv ℂ (swapRows e)).toRingEquiv.toRingHom (renameEquiv ℂ (swapRows e)).surjective
    (change_variables (swapRows e) (imagePoint M ∘ pack n) (coords ∘ integerImage m) V hs))

theorem rotund_pack (V : Set (Ambient (Fin n))) (hne : V.Nonempty) :
    rotund (pack n '' V) ↔ Rotund V := by
  constructor
  · intro h κ inst m hm
    by_cases hk : 1 ≤ Fintype.card κ
    · let e := (Fintype.equivFin κ).symm
      rw [← image_dim e m V]
      exact h _ _ hk (hm.comp e e.injective)
    · rw [show Fintype.card κ = 0 by omega, Nat.cast_zero]
      let J := vanishingIdeal ℂ (coords '' (integerImage m '' V))
      have : Nontrivial (AmbientPoly κ ⧸ J) := by
        apply Ideal.Quotient.nontrivial_iff.mpr
        intro ht
        obtain ⟨p,hp⟩ := hne
        have h1 : (1 : AmbientPoly κ) ∈ J := by rw [ht]; trivial
        have he := mem_poly_ideal.mp h1 _ (Set.mem_image_of_mem _ (Set.mem_image_of_mem _ hp))
        simp only [map_one,one_ne_zero] at he
      exact ringKrullDim_nonneg_of_nontrivial
  · intro h k M _ hm
    have he := image_dim (Equiv.refl (Fin k)) (fun i j => M i j) V
    change dimCl (imagePoint M '' (pack n '' V)) = _ at he
    rw [he]
    have hh := h (Fin k) (fun i j => M i j) hm
    rw [Fintype.card_fin] at hh
    exact hh

end EACOMA
end
