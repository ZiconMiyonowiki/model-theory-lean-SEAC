import SEAC.AxFrameLift
import SEAC.AxDescent
import Mathlib.Order.Filter.AtTopBot.Finset

/-!
# A single principal open excluding all low-rank exponential points
whose multiplicative coordinates are not all in the base field
-/

noncomputable section
namespace SEAC.Ax
open Set Filter MvPolynomial
open scoped Classical

variable {ι : Type} {K : Flag.Base} {X Y : ι → ℂ}

theorem principal_avoid (P : (ι → ℂ) → (ι → ℂ) → Prop)
    (h : ∀ (I : Type) (u : Ultrafilter I) (z y : I → ι → ℂ), (∀ a, P (z a) (y a)) →
      Avoids K X Y u z y → False) :
    ∃ p : MvPolynomial (ι ⊕ ι) K, aeval (Sum.elim X Y) p ≠ 0 ∧
      ∀ z y, P z y → aeval (Sum.elim z y) p = 0 := by
  by_contra! hbad
  let S := {p : MvPolynomial (ι ⊕ ι) K // aeval (Sum.elim X Y) p ≠ 0}
  let I := Finset S
  have hh (a : I) : ∃ z y, P z y ∧
      ∀ p ∈ a, aeval (Sum.elim z y) p.val ≠ 0 := by
    let q := ∏ p ∈ a, p.val
    have hq : aeval (Sum.elim X Y) q ≠ 0 := by
      rw [show q = ∏ p ∈ a, p.val from rfl,map_prod,Finset.prod_ne_zero_iff]
      exact fun p _ => p.property
    obtain ⟨z,y,hz,hq'⟩ := hbad q hq
    unfold q at hq'
    rw [map_prod,Finset.prod_ne_zero_iff] at hq'
    exact ⟨z,y,hz,hq'⟩
  choose z y hz he using hh
  let u := Ultrafilter.of (atTop : Filter I)
  apply h I u z y hz
  intro p hp
  let p' : S := ⟨p,hp⟩
  have ev : ∀ᶠ a in (u : Filter I), {p'} ≤ a :=
    (eventually_ge_atTop ({p'} : Finset S)).filter_mono (Ultrafilter.of_le _)
  exact ev.mono fun a ha => he a p' (Finset.singleton_subset_iff.mp ha)

variable [Fintype ι] [IsAlgClosed K]

theorem uniform_frame
    (hy : ∀ i, Y i ≠ 0) (hf : Flag.Free K X Y)
    (hs : Flag.Strict K X Y) (hd : Flag.dim K X Y ⊤ = Fintype.card ι) :
    ∃ p : MvPolynomial (ι ⊕ ι) K, aeval (Sum.elim X Y) p ≠ 0 ∧
      ∀ z y : ι → ℂ, Flag.Satisfies K X Y z y → (∀ i, y i ≠ 0) →
        aeval (Sum.elim z y) p ≠ 0 → (∃ s t, Frame K s t z y) → ∀ i, y i ∈ K := by
  let P (z y : ι → ℂ) := Flag.Satisfies K X Y z y ∧ (∀ i, y i ≠ 0) ∧
    (∃ s t, Frame K s t z y) ∧ ¬ ∀ i, y i ∈ K
  have hn (I : Type) (u : Ultrafilter I) (z y : I → ι → ℂ)
      (hz : ∀ a, P (z a) (y a)) (ha : Avoids K X Y u z y) : False := by
    have model := model_of_kernel hy hf hs hd (vec_kernel ha fun a => (hz a).1)
    have ev : ∀ᶠ a in (u : Filter I), ∃ s t, Frame K s t (z a) (y a) :=
      Eventually.of_forall fun a => (hz a).2.2.1
    obtain ⟨s,hs'⟩ := Ultrafilter.eventually_exists_iff.mp ev
    obtain ⟨t,ht⟩ := Ultrafilter.eventually_exists_iff.mp hs'
    obtain ⟨he,m,hm⟩ := lift_frame ht (fun a => (hz a).2.1) model (fun a => (hz a).2.2.2)
    exact no_varying_row model.free he m hm
  obtain ⟨p,hp,h⟩ := principal_avoid P hn
  refine ⟨p,hp,fun z y hz hu hq hi => ?_⟩
  by_contra he
  exact hq (h z y ⟨hz,hu,hi,he⟩)

variable {A : Submodule ℚ ℂ}

theorem uniform (sc : Flag.RelativeSC K A)
    (hy : ∀ i, Y i ≠ 0) (hf : Flag.Free K X Y)
    (hs : Flag.Strict K X Y) (hd : Flag.dim K X Y ⊤ = Fintype.card ι) :
    ∃ p : MvPolynomial (ι ⊕ ι) K, aeval (Sum.elim X Y) p ≠ 0 ∧
      ∀ z : ι → ℂ, Flag.Satisfies K X Y z (Complex.exp ∘ z) →
        aeval (Sum.elim z (Complex.exp ∘ z)) p ≠ 0 →
        ¬ LinearIndependent ℚ (A.mkQ ∘ z) → ∀ i, Complex.exp (z i) ∈ K := by
  obtain ⟨p,hp,h⟩ := uniform_frame hy hf hs hd
  exact ⟨p,hp,fun z hz hq hi =>
    h z _ hz (fun i => Complex.exp_ne_zero _) hq (find_frame sc hi)⟩

end SEAC.Ax
