import SEAC.FiniteRankTerms

/-!
# Joint support on a fixed principal open of the strict locus
-/

noncomputable section
namespace SEAC.FiniteRank
open MvPolynomial Geo
open scoped Classical

variable {ι : Type} [Fintype ι] {K : Flag.Base} {x y : ι → ℂ}

def subsums (x y : ι → ℂ) (Q : Eqn K ι) : Finset (Finset (Exponent ι)) :=
  Q.support.powerset.filter (MinimalSum (value Q x y))

omit [Fintype ι] in
theorem mem_subsums {S : Finset (Exponent ι)} {Q : Eqn K ι} :
    S ∈ subsums x y Q ↔ S ⊆ Q.support ∧ MinimalSum (value Q x y) S := by
  simp only [subsums,Finset.mem_filter,Finset.mem_powerset]

abbrev Pieces (x y : ι → ℂ) (E : Finset (Eqn K ι)) :=
  Σ Q : E, ↥(subsums x y Q.val)

def family (x y : ι → ℂ) (E : Finset (Eqn K ι)) (p : Pieces x y E) : Block ι :=
  ofSubsum p.1.val p.2.val ((mem_subsums.mp p.2.property).2.1)

theorem family_open (x y : ι → ℂ) (E : Finset (Eqn K ι)) :
    ∃ P : Eqn K ι, OpenAt x y P ∧
      ∀ z, Candidate x y P z → ∀ p, (family x y E p).valid z := by
  choose P hP h using fun p : Pieces x y E => valid_open ((mem_subsums.mp p.2.property).2)
  exact ⟨∏ p, P p,open_all _ hP,fun z hz p => h p z ⟨hz.1,open_each hz.2 p⟩⟩

theorem family_twist {E : Finset (Eqn K ι)} (hE : ∀ Q ∈ E, aeval (Sum.elim x y) Q = 0)
    (u : ι → ℤ) (hu : ∀ k, pairing u (differences (family x y E) k) = 0) :
    ∀ Q ∈ E, aeval (Sum.elim x (twist u y)) Q = 0 := by
  intro Q hQ
  rw [← value_sum]
  apply sum_transfer ((value_sum Q x y).trans (hE Q hQ))
  intro S hs hm
  let p : Pieces x y E := ⟨⟨Q,hQ⟩,⟨S,mem_subsums.mpr ⟨hs,hm⟩⟩⟩
  exact transfer_subsum hm u (fun i j => hu ⟨p,i,j⟩)

/-- All minimal vanishing subsums of finitely many equations suffice.
Every joint kernel vector would give a forbidden torus scaling. -/
theorem support_family (hK : Flag.FiniteBase K) (hy : ∀ i, y i ≠ 0)
    (hf : Flag.Free K x y) (hs : Flag.Strict K x y)
    (hd : Flag.dim K x y ⊤ = Fintype.card ι) :
    ∃ (J : Type) (_ : Fintype J) (b : J → Block ι) (P : Eqn K ι),
      OpenAt x y P ∧ Separates (differences b) ∧
      ∀ z, Candidate x y P z → ∀ j, (b j).valid z := by
  obtain ⟨E,hE,hm⟩ := finite_equations K x y
  obtain ⟨P,hP,h⟩ := family_open x y E
  refine ⟨Pieces x y E,inferInstance,family x y E,P,hP,integral_test ?_,h⟩
  intro u hu
  by_contra hn
  exact no_twist hK hy hf hs hd hn (hm _ _ (family_twist hE u hu))

end SEAC.FiniteRank
