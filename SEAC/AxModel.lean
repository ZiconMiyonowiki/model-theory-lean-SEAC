import SEAC.AxLift
import SEAC.AxComparison
import SEAC.Flag

/-!
# Transfer of the ordinary strict integer-row tests
-/

noncomputable section
namespace SEAC.Ax
open Set Cardinal Module Submodule
open EAC21.Arc
open scoped Classical
open IntermediateField

variable {K : Flag.Base} {E ι : Type} [Field E] [Algebra K E] [Fintype ι]
    {X Y : ι → ℂ} {x y : ι → E}

def AddFree (K : Type) [Field K] [Algebra K E] (x : ι → E) : Prop :=
  ∀ m : ι → ℤ, m ≠ 0 → ¬ ∃ c : K, algebraMap K E c = dot x m

structure Model (K : Type) [Field K] [Algebra K E] (x y : ι → E) : Prop where
  unit : ∀ i, y i ≠ 0
  free : AddFree K x
  total : deg K (range x ∪ range y) = Fintype.card ι
  strict : StrictRows K x y

theorem model_of_kernel (hy : ∀ i, Y i ≠ 0) (hf : Flag.Free K X Y)
    (hs : Flag.Strict K X Y) (hd : Flag.dim K X Y ⊤ = Fintype.card ι)
    (hk : RingHom.ker (MvPolynomial.aeval (R := K) (Sum.elim X Y)) =
      RingHom.ker (MvPolynomial.aeval (R := K) (Sum.elim x y))) : Model K x y := by
  obtain ⟨f,hf'⟩ := lift_generic hk
  let U := adjoin K (range (Sum.elim X Y))
  let u : ι → U := fun i => ⟨X i,subset_adjoin _ _ ⟨.inl i,rfl⟩⟩
  let v : ι → U := fun i => ⟨Y i,subset_adjoin _ _ ⟨.inr i,rfl⟩⟩
  have hfx : f ∘ u = x := funext fun i => hf' (.inl i)
  have hfy : f ∘ v = y := funext fun i => hf' (.inr i)
  rw [← hfx,← hfy]
  constructor
  · intro i
    exact (map_ne_zero f).mpr (fun h => hy i (congrArg Subtype.val h))
  · intro m hn
    rintro ⟨c,he⟩
    rw [dot_map,← f.commutes] at he
    have e : algebraMap K ℂ c = dot (U.val ∘ u) m := by
      rw [dot_map,← U.val.commutes,f.injective he]
    apply (hf m hn).1
    change IsAlgebraic K (dot (U.val ∘ u) m)
    rw [← e]
    exact isAlgebraic_algebraMap c
  · exact (deg_pair_map f u v).trans ((deg_pair_map U.val u v).symm.trans
      ((Flag.dim_top K X Y).symm.trans hd))
  · intro κ inst m hi hp hn
    have hr : Flag.rank (span ℤ (range m)) = Fintype.card κ := finrank_span_eq_card hi
    have hg := hs.gap (span ℤ (range m)) (hr.symm ▸ hp) (hr.symm ▸ hn)
    rw [hr,Flag.matrix_projection K X hy m] at hg
    rw [deg_projection_map,← deg_projection_map U.val]
    exact hg

end SEAC.Ax
