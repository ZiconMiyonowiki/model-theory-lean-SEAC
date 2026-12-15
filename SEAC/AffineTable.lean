import SEAC.PeriodBasis
import SEAC.FuncAffine

/-!
# Coordinates of an affine span over a finite rational space

The last parameter records the period explicitly. Slopes use the
selected coordinates of the point and the remaining fixed generators.
-/

noncomputable section
namespace SEAC.Pos
open Set

variable {ι κ η : Type} [Fintype κ] [Fintype η] {A : Submodule ℚ ℂ}
  {a : η → ℂ} {u : κ → ℂ} {z : ι → ℂ}

def pack (q : ι → κ ⊕ η → ℚ) (r : ι → ℚ) : Func.Labels ι κ η → ℚ :=
  fun p => Sum.elim (q p.1 ∘ Sum.inl) (Sum.elim (q p.1 ∘ Sum.inr) (fun _ => r p.1)) p.2

theorem pack_eq (a : η → ℂ) (q : ι → κ ⊕ η → ℚ) (r : ι → ℚ) (u : κ → ℂ) (i : ι) :
    Func.affinePosition a Rel.tau (pack q r) u i =
      dot (Sum.elim u a) (q i) + r i • Rel.tau := by
  rw [dot_sum,dot_eq,dot_eq,Rat.smul_def,mul_comm (r i : ℂ)]
  rfl

def subtuple (z : ι → ℂ) (s : Finset ι) : s → ℂ := fun i => z i

structure Table (A : Submodule ℚ ℂ) (a : η → ℂ) (z : ι → ℂ) (s : Finset ι)
    (q : ι → s ⊕ η → ℚ) (r : ι → ℚ) : Prop where
  ind : LinearIndependent ℚ (A.mkQ ∘ subtuple z s)
  eqn : ∀ i, z i = dot (Sum.elim (subtuple z s) a) (q i) + r i • Rel.tau

theorem table [Fintype ι] (ha : Parameters A a) (z : ι → ℂ) :
    ∃ (s : Finset ι) (q : ι → s ⊕ η → ℚ) (r : ι → ℚ), Table A a z s q r := by
  obtain ⟨s,hi,hg⟩ := pivots A z
  choose c hc using fun i => hg (z i) (Submodule.subset_span (mem_range_self i))
  choose t r hr using fun i => ha.express _ (hc i)
  refine ⟨s,fun i => Sum.elim (c i) (t i),r,hi,fun i => ?_⟩
  rw [dot_sum,add_assoc]
  exact (sub_eq_iff_eq_add'.mp (hr i))

variable {s : Finset ι} {q : ι → s ⊕ η → ℚ} {r : ι → ℚ}

theorem Table.position (h : Table A a z s q r) :
    Func.affinePosition a Rel.tau (pack q r) (subtuple z s) = z :=
  funext fun i => (pack_eq a q r _ i).trans (h.eqn i).symm

theorem Table.project (h : Table A a z s q r) (ha : Parameters A a) (i : ι) :
    A.mkQ (z i) = ∑ j : s, q i (.inl j) • A.mkQ (z j) := by
  have ht : dot a (q i ∘ Sum.inr) + r i • Rel.tau ∈ A :=
    A.add_mem (dot_mem ha.mem _) (A.smul_mem _ ha.period)
  have hv : A.mkQ (dot a (q i ∘ Sum.inr) + r i • Rel.tau) = 0 := by
    rwa [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  calc
    _ = A.mkQ (dot (Sum.elim (subtuple z s) a) (q i) + r i • Rel.tau) :=
      congrArg A.mkQ (h.eqn i)
    _ = _ := by
      rw [dot_sum,add_assoc,map_add,hv,add_zero]
      simp [dot,subtuple]

theorem Table.pivot (h : Table A a z s q r) (ha : Parameters A a) (k : s) :
    q k (.inl k) = 1 := by
  classical
  let f := (A.mkQ ∘ subtuple z s)
  let e : s → ℚ := Pi.single k 1
  have he : ∑ j, e j • f j = f k := by
    rw [Finset.sum_eq_single k (fun j _ hj => by simp [e,hj]) (by simp)]
    simp [e]
  have hzero : ∑ j, (q k (.inl j) - e j) • f j = 0 := by
    simp only [sub_smul,Finset.sum_sub_distrib,he,sub_eq_zero]
    exact (h.project ha k).symm
  have hx := Fintype.linearIndependent_iff.mp h.ind _ hzero k
  simpa [e,sub_eq_zero] using hx

end SEAC.Pos
