import SEAC.DomSlice
import EAC21.DefTerms
import EAC21.RealBase
import Mathlib.Topology.Compactness.Lindelof

/-!
# A phase omitted by the regular fibres along a real ray
-/
noncomputable section
namespace SEAC.Dom
open Filter Topology Set EAC21 MvPolynomial
open scoped Classical BigOperators
variable {ι σ : Type} [Fintype ι] [Fintype σ]

open EAC21.Separating EAC21.RealGeometry

variable {p : Ideal (MvPolynomial σ ℂ)}

/-- The regular locus of a level of the augmented system. The actual
branch is inside this locus and no choice of a branch is required here. -/
def regularFibre (F : Family p) (x : Aff F.free) : Set (Aff σ) :=
  {w | F.project w = x ∧ F.system w = 0 ∧ eval w F.jac ≠ 0}

theorem regularFibre_countable (F : Family p) (x : Aff F.free) :
    (regularFibre F x).Countable := by
  apply IsLindelof.countable_of_isDiscrete (HereditarilyLindelofSpace.isLindelof _)
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro w hw
  obtain ⟨ψ,_,_,hl,_⟩ := analytic_inverse (F.chartMap_analytic w) (F.chartMap_bijective hw.2.2)
  obtain ⟨U,hu,ho,hm⟩ := mem_nhds_iff.mp hl
  refine ⟨U,ho,subset_antisymm ?_ (singleton_subset_iff.mpr ⟨hm,hw⟩)⟩
  intro v hv
  have he : F.chartMap v = F.chartMap w :=
    Prod.ext (hv.2.1.trans hw.1.symm) (hv.2.2.1.trans hw.2.1.symm)
  exact (hu hv.1).symm.trans ((congrArg ψ he).trans (hu hm))

def phase (z : ℂ) : ℂ := z / (‖z‖ : ℂ)
def angleExp (s : ℝ) : ℂ := Complex.exp (s * Complex.I)

theorem phase_exp (z : ℂ) : phase (Complex.exp z) = angleExp z.im := by
  unfold phase angleExp
  rw [Complex.norm_exp,Complex.ofReal_exp,← Complex.exp_sub]
  exact congrArg Complex.exp (eq_sub_iff_add_eq'.mpr (Complex.re_add_im z)).symm

/-- Countably many fibres jointly miss some phase. -/
theorem missed_at_integers (F : Family p) (u : ℝ → Aff F.free)
    (f : Aff σ → ℂ) :
    ∃ θ : ℝ, ∀ n : ℕ, ∀ w ∈ regularFibre F (u n), f w ≠ angleExp θ := by
  let A (n : ℕ) (j : ℤ) :=
    (fun w => (Complex.log (f w) + j * (2 * Real.pi * Complex.I)).im) '' regularFibre F (u n)
  have hct : (⋃ n, ⋃ j, A n j).Countable :=
    Set.countable_iUnion fun n => Set.countable_iUnion fun j =>
      (regularFibre_countable F _).image _
  obtain ⟨θ,hθ⟩ : ∃ θ : ℝ, θ ∉ ⋃ n, ⋃ j, A n j := by
    by_contra! hn
    exact Set.not_countable_univ (hct.mono fun t _ => hn t)
  refine ⟨θ,fun n w hw he => ?_⟩
  have hn : f w ≠ 0 := he.symm ▸ (Complex.exp_ne_zero _)
  obtain ⟨j,hj⟩ := Complex.exp_eq_exp_iff_exists_int.mp
    (show Complex.exp (θ * Complex.I) = Complex.exp (Complex.log (f w)) by
      rw [Complex.exp_log hn]; exact he.symm)
  apply hθ
  exact mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨j,w,hw,by dsimp only; rw [← hj]; simp⟩⟩

/-- A unary definable predicate false at every natural number is false
on a tail. We only use the real geometry's bound on separated tuples. -/
theorem tail_of_missed_integers {p : ℝ → Prop} {G : Geometry}
    (h : EAC21.RealGeometry.Rel G (fun x : Vec (Empty ⊕ Unit) => p (x (Sum.inr ()))))
    (hn : ∀ n : ℕ, ¬ p n) : ∀ᶠ t : ℝ in atTop, ¬ p t := by
  obtain ⟨N,hN⟩ := G.lines h
  by_contra hh
  have hp : ∃ᶠ t in atTop, p t := hh
  have hs (n : ℕ) : ∃ s : Finset ℝ, s.card = n ∧ Separated p s := by
    induction n with
    | zero => exact ⟨∅,rfl,by simp [Separated]⟩
    | succ n ih =>
      obtain ⟨s,hs',hsep⟩ := ih
      obtain ⟨B,hB⟩ := s.finite_toSet.bddAbove
      obtain ⟨m,hm⟩ := exists_nat_gt B
      obtain ⟨x,hx,hmem⟩ := frequently_atTop.mp hp (m + 1 : ℝ)
      have hx' : (m : ℝ) < x := by linarith
      have hless (t : ℝ) (ht : t ∈ s) : t < m := lt_of_le_of_lt (hB ht) hm
      have hne : x ∉ s := fun h' => (hless _ h').not_ge hx'.le
      refine ⟨insert x s,by rw [Finset.card_insert_of_notMem hne,hs'],?_,?_⟩
      · intro t ht
        rcases Finset.mem_insert.mp ht with rfl|ht
        · exact hmem
        · exact hsep.1 _ ht
      · intro t ht v hv htv
        rcases Finset.mem_insert.mp ht with rfl|ht' <;>
          rcases Finset.mem_insert.mp hv with rfl|hv'
        · exact (lt_irrefl _ htv).elim
        · exact (htv.not_ge ((hless _ hv').trans hx').le).elim
        · exact ⟨m,hless _ ht',hx',hn m⟩
        · exact hsep.2 _ ht' _ hv' htv
  obtain ⟨s,he,hsep⟩ := hs (N+1)
  have hle := hN 0 s hsep
  omega


def decode (y : Vec (σ × Bool)) : Aff σ :=
  fun i => unpack (fun b => y (i,b))

omit [Fintype σ] in
theorem decode_surjective : Function.Surjective (decode (σ := σ)) := by
  intro w
  exact ⟨fun i => pack (w i.1) i.2,by funext i; rfl⟩

def ray (v : Aff ι) (t : ℝ) : Aff ι := (t : ℂ) • v

variable {q : Ideal (AmbientPoly ι)}

/-- Projection of the polynomial fibre and a fixed phase condition
is a definable real set. The constants are allowed to be complex. -/
theorem regular_phase_def (G : Geometry) (F : Family q) (b v : Aff ι) (j : ι ⊕ ι) (a o : ℂ) :
    EAC21.RealGeometry.Rel G (fun x : Vec (Empty ⊕ Unit) =>
      ∃ w ∈ regularFibre F (specialize F.free b (ray v (x (Sum.inr ())))), phase (w j / a) = o) := by
  let U := Empty ⊕ Unit
  let W := (ι ⊕ ι) × Bool
  let S (x : Vec U) (w : Aff (ι ⊕ ι)) :=
    w ∈ regularFibre F (specialize F.free b (ray v (x (Sum.inr ()))) ) ∧ phase (w j / a) = o
  have hd (x : Vec U) : (∃ y : Vec W, S x (decode y)) ↔ ∃ w, S x w := by
    constructor
    · exact fun ⟨y,hy⟩ => ⟨_,hy⟩
    · rintro ⟨w,hw⟩
      obtain ⟨y,hy⟩ := decode_surjective w
      exact ⟨y,by rwa [hy]⟩
  suffices h : EAC21.RealGeometry.Rel G (fun x : Vec U => ∃ y : Vec W, S x (decode y)) from
    h.congr hd
  apply EAC21.RealGeometry.Rel.ex
  let w (x : Vec (U ⊕ W)) := decode (x ∘ Sum.inr)
  have hw (i : ι ⊕ ι) : Cfn G (fun x => w x i) :=
    Cfn.read G (fun b => Sum.inr (i,b))
  have ht : Cfn G (fun x : Vec (U ⊕ W) => (x (Sum.inl (Sum.inr ())) : ℂ)) :=
    Cfn.ofReal (Fn.coord G _)
  have hu (i : F.free) :
      Cfn G (fun x : Vec (U ⊕ W) =>
        specialize F.free b (ray v (x (Sum.inl (Sum.inr ())))) i) := by
    obtain ⟨i,hi⟩ := i
    cases i with
    | inl k => exact Cfn.const G (b k)
    | inr k => exact ht.mul (Cfn.const G (v k))
  have hproj := EAC21.RealGeometry.Rel.all fun i : F.free => (hw i.val).eq (hu i)
  have hsys := EAC21.RealGeometry.Rel.all fun i : F.Dep =>
    (Cfn.eval (u := w) hw (F.eqn i)).eq (Cfn.const G 0)
  have hj := (Cfn.eval (u := w) hw F.jac).ne (Cfn.const G 0)
  have hf := (hw j).div (Cfn.const G a)
  have hphase := (hf.div (Cfn.ofReal hf.norm)).eq (Cfn.const G o)
  apply ((hproj.and (hsys.and hj)).and hphase).congr
  intro x
  exact and_congr (and_congr funext_iff.symm (and_congr funext_iff.symm Iff.rfl)) Iff.rfl

theorem regular_phase_tail (F : Family q) (b v : Aff ι) (j : ι ⊕ ι) (a : ℂ) :
    ∃ θ : ℝ, ∀ᶠ t : ℝ in atTop,
      ∀ w ∈ regularFibre F (specialize F.free b (ray v t)), phase (w j / a) ≠ angleExp θ := by
  obtain ⟨G⟩ := has_geometry
  obtain ⟨θ,hθ⟩ := missed_at_integers F (fun t => specialize F.free b (ray v t))
    (fun w => phase (w j / a))
  refine ⟨θ,?_⟩
  have ht := tail_of_missed_integers
    (p := fun t => ∃ w ∈ regularFibre F (specialize F.free b (ray v t)), phase (w j / a) = angleExp θ)
    (regular_phase_def G F b v j a (angleExp θ))
    (by rintro n ⟨w,hw,he⟩; exact hθ n w hw he)
  filter_upwards [ht] with t ht w hw he using ht ⟨w,hw,he⟩

end SEAC.Dom
