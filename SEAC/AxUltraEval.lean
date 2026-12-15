import SEAC.AxModel
import SEAC.AxUltraRows
import Mathlib.Order.Filter.Finite

/-!
# Polynomial equations at the ultraproduct point
-/

noncomputable section
namespace SEAC.Ax
open Filter MvPolynomial
open scoped Classical

variable {I ι : Type} {K : Flag.Base} {X Y : ι → ℂ}
    {z y : I → ι → ℂ} {u : Ultrafilter I}

def Avoids (K : Flag.Base) (X Y : ι → ℂ) (u : Ultrafilter I)
    (z y : I → ι → ℂ) : Prop :=
  ∀ p : MvPolynomial (ι ⊕ ι) K, aeval (Sum.elim X Y) p ≠ 0 →
    ∀ᶠ a in (u : Filter I), aeval (Sum.elim (z a) (y a)) p ≠ 0

theorem vec_sum (u : Ultrafilter I) (z y : I → ι → ℂ) :
    vec u (fun a => Sum.elim (z a) (y a)) = Sum.elim (vec u z) (vec u y) := by
  funext i
  cases i <;> rfl

theorem vec_eval (u : Ultrafilter I) (z : I → ι → ℂ) (p : MvPolynomial ι K) :
    aeval (vec u z) p = pack u (fun a => aeval (z a) p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [aeval_C]
    rfl
  | add p q hp hq =>
    simp only [map_add,hp,hq]
    rfl
  | mul_X p i hp =>
    simp only [map_mul,hp,aeval_X]
    rfl

theorem vec_kernel (h : Avoids K X Y u z y)
    (hs : ∀ a, Flag.Satisfies K X Y (z a) (y a)) :
    RingHom.ker (aeval (R := K) (Sum.elim X Y)) =
      RingHom.ker (aeval (R := K) (Sum.elim (vec u z) (vec u y))) := by
  ext p
  rw [RingHom.mem_ker,RingHom.mem_ker,← vec_sum,vec_eval,pack_zero]
  constructor
  · exact fun hp => Eventually.of_forall fun a => hs a _ hp
  · intro he
    by_contra hn
    obtain ⟨a,ha,ha'⟩ := (he.and (h _ hn)).exists
    exact ha' ha

theorem vec_nonconstant [Fintype ι] (u : Ultrafilter I) (hn : ∀ a, ¬ ∀ i, y a i ∈ K) :
    ¬ ∀ i, ∃ c : Up u K, algebraMap (Up u K) (Up u ℂ) c = vec u y i := by
  intro he
  have h (i : ι) : ∀ᶠ a in (u : Filter I), y a i ∈ K :=
    (up_constant u K (fun a => y a i)).mp (he i)
  obtain ⟨a,ha⟩ := (eventually_all.mpr h).exists
  exact hn a ha

theorem event_choice {α : Type} [Nonempty α] {P : I → α → Prop}
    (h : ∀ᶠ a in (u : Filter I), ∃ b, P a b) :
    ∃ f : I → α, ∀ᶠ a in (u : Filter I), P a (f a) := by
  let f (a : I) := if h : ∃ b, P a b then h.choose else Classical.arbitrary α
  exact ⟨f,h.mono fun a ha => by simpa [f,ha] using ha.choose_spec⟩

end SEAC.Ax
