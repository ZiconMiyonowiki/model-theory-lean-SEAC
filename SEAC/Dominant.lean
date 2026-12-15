import SEAC.PlaneCover
import SEAC.AvoidBad
import SEAC.Ax

/-!
# Strong exponential algebraic closedness for dominant additive projection

The only external arithmetic hypothesis of the geometric theorem is
the tuple Schanuel statement, passed explicitly. On the relative
level we first choose both principal opens and the rate of growth,
then the grid size, and only then the exponential point.
-/

noncomputable section
namespace SEAC
open Geo Pos Filter MvPolynomial EAC21

theorem dominant_points : DominantPoints := by
  intro ι _ K A x y hK hclosed sc hA hy hf hs hd hn ha
  let _ := hclosed
  obtain ⟨j⟩ := Fintype.card_pos_iff.mp hn
  let _ : Nonempty ι := ⟨j⟩
  obtain ⟨P,hP,hax⟩ := Ax.uniform_all hy hf hs hd
  obtain ⟨Q,S,T,hQ,hst,hcover⟩ := cover_plane hA (dominant_data hd ha).2
  have hp : aeval (Sum.elim x y) (P * Q) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hP hQ
  obtain ⟨b,D,hb⟩ := avoid_bad hK hf hs hd ha hy hp j
  obtain ⟨m,hgood,hm⟩ := (hb.and ((hst.mul (Slow.const D)).below b)).exists
  obtain ⟨z,hz,hR,hv,ht⟩ := hgood (S (m^b)) (T (m^b)) (hm _ le_rfl)
  obtain ⟨hmod,hpq⟩ := hz
  rw [map_mul,mul_ne_zero_iff] at hpq
  rcases hax z hmod hpq.1 A sc with ⟨_,he⟩|⟨_,hc,hplane⟩
  · exact ⟨z,hmod,he⟩
  · rcases hcover (m^b) z ⟨hmod,hpq.2⟩ hplane hR with ⟨v,hvs,hne,he⟩|he
    · exact (hv v hvs hne he).elim
    · exact (ht (hc j) (he j)).elim

/-- Case p = n, including varieties of dimension greater than n. -/
theorem seac_dominant (sc : Rel.SC) {n : ℕ} {V : Set (Ambient (Fin n))} {a : Aff (Fin n)}
    (hn : 0 < n) (hv : EACOMA.Admissible V) (ha : a ∈ torus _)
    (hp : additiveDimension V = n) : Strong V a :=
  strong_of_dominant (extensions sc) dominant_points hn hv ha hp

end SEAC
