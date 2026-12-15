import SEAC.Plane
import SEAC.PeriodSize

/-!
# Equations and short relations on the affine branch
-/

noncomputable section
namespace SEAC.Pos
open MvPolynomial Func Geo

variable {ι η : Type} [Fintype ι] [Fintype η] {K : Geo.Base ℂ}
  {A : Submodule ℚ ℂ} {x y z : ι → ℂ} {a : η → ℂ}
  {s : Finset ι} {q : ι → s ⊕ η → ℚ} {r : ι → ℚ}

def PlaneAt (K : Geo.Base ℂ) (x y : ι → ℂ) (A : Submodule ℚ ℂ) (z : ι → ℂ) : Prop :=
  ∀ v : ι → ℂ, (∀ m : Flag.Row ι, Flag.rowAdd z m ∈ A → Flag.rowAdd v m = 0) →
    models K x y (z + v) (Complex.exp ∘ z)

theorem Table.on_plane (h : Table A a z s q r) (ha : Parameters A a)
    (hp : PlaneAt K x y A z) (u : s → ℂ) :
    models K x y (affinePosition a Rel.tau (pack q r) u) (Complex.exp ∘ z) := by
  simpa only [add_sub_cancel] using hp _ (h.orthogonal_shift ha u)

theorem Table.on_line (h : Table A a z s q r) (ha : Parameters A a)
    (hp : PlaneAt K x y A z) (j : s) :
    models K x y (fun i => z i + (direction q j i : ℂ)) (Complex.exp ∘ z) :=
  hp _ (h.orthogonal_cast ha j)

theorem plane_family (hy : ∀ i, IsAlgebraic (Algebra.adjoin K (Set.range x)) (y i)) :
    ∃ (Q : Eqn K ι) (P : Family ι), aeval (Sum.elim x y) Q ≠ 0 ∧
      ∀ (A : Submodule ℚ ℂ) (a : η → ℂ), Parameters A a →
        ∀ (z : ι → ℂ) (s : Finset ι) (q : ι → s ⊕ η → ℚ) (r : ι → ℚ),
        Table A a z s q r → Candidate x y Q z → PlaneAt K x y A z →
        Along P a Rel.tau (fun _ => 1) (pack q r) (Complex.exp ∘ z) := by
  obtain ⟨Q,P,hQ,hP⟩ := fiber_family hy
  refine ⟨Q,P,hQ,fun A a ha z s q r h hz hp i => ?_⟩
  obtain ⟨p,hp',hne,he⟩ := hP _ _ hz.2 i
  refine ⟨p,hp',⟨subtuple z s,by rw [h.position]; exact hne⟩,fun u => ?_⟩
  rw [one_mul]
  exact he _ (h.on_plane ha hp u)

def support (z : ι → ℂ) (s : Finset ι) (a : η → ℂ) : s ⊕ η → ℂ :=
  Sum.elim (subtuple z s) a

theorem short_on_plane (P : Family ι) (a : η → ℂ) (s : Finset ι) :
    ∃ f : ℕ → ℕ, Slow f ∧
      ∀ (A : Submodule ℚ ℂ) (z : ι → ℂ) (q : ι → s ⊕ η → ℚ) (r : ι → ℚ),
      Table A a z s q r → Along P a Rel.tau (fun _ => 1) (pack q r) (Complex.exp ∘ z) →
      ∀ H : ℕ, 1 ≤ H → HeightLE (pack q r) H →
        ∀ j, HasShort (Complex.exp ∘ extra (z j) (support z s a)) (f H) := by
  obtain ⟨T,ht⟩ := position_family (κ := s) P a Rel.tau (fun _ : ι => 1) (Complex.exp ∘ a)
  obtain ⟨f,hf,hs⟩ := short_family (ι := Unit ⊕ (s ⊕ η)) T
  refine ⟨f,hf,fun A z q r h he H hH hq j => ?_⟩
  apply hs H hH (pack q r) _ hq (fun _ => Complex.exp_ne_zero _)
  · have hv := ht (pack q r) (Complex.exp ∘ z) (fun _ => one_ne_zero) he
    rintro (i|i|i)
    · exact hv (.inl j)
    · exact hv (.inl i)
    · exact hv (.inr i)
  · exact extra_relation (h.eqn j)

end SEAC.Pos
