import SEAC.Model

/-!
# Regular expressions on a locus

These elementary operations suffice for the two halves of every integral
projection, including all negative exponents. Denominators are checked both
on the given points and at the function-field point.
-/

noncomputable section
namespace SEAC.Geo
open MvPolynomial

variable {ι β α : Type} {F : Type} [Field F] [Algebra ℂ F]
variable {V : Set β} {e : β → ι → ℂ} {x : ι → F}

def Good (V : Set β) (e : β → ι → ℂ) (x : ι → F) (a : F) (u : β → ℂ) : Prop :=
  ∃ P Q : MvPolynomial ι ℂ, aeval x Q ≠ 0 ∧ aeval x P = a * aeval x Q ∧
    ∀ b ∈ V, eval (e b) Q ≠ 0 ∧ eval (e b) P = u b * eval (e b) Q

namespace Good
variable {a b : F} {u v : β → ℂ}

theorem scalar (c : ℂ) : Good V e x (algebraMap ℂ F c) (fun _ => c) :=
  ⟨C c,1,by simp,by simp,fun _ _ => by simp⟩

theorem coord (i : ι) : Good V e x (x i) (fun t => e t i) :=
  ⟨X i,1,by simp,by simp,fun _ _ => by simp⟩

theorem add (h : Good V e x a u) (k : Good V e x b v) :
    Good V e x (a + b) (fun t => u t + v t) := by
  obtain ⟨P,Q,hq,hp,H⟩ := h
  obtain ⟨R,S,hs,hr,J⟩ := k
  refine ⟨P*S+R*Q,Q*S,by rw [map_mul]; exact mul_ne_zero hq hs, ?_, ?_⟩
  · rw [map_add,map_mul,map_mul,map_mul,hp,hr]; ring
  intro t ht
  obtain ⟨hq',hp'⟩ := H t ht
  obtain ⟨hs',hr'⟩ := J t ht
  rw [map_mul,map_add,map_mul,map_mul,hp',hr']
  exact ⟨mul_ne_zero hq' hs',by ring⟩

theorem mul (h : Good V e x a u) (k : Good V e x b v) :
    Good V e x (a * b) (fun t => u t * v t) := by
  obtain ⟨P,Q,hq,hp,H⟩ := h
  obtain ⟨R,S,hs,hr,J⟩ := k
  refine ⟨P*R,Q*S,by rw [map_mul]; exact mul_ne_zero hq hs, ?_, ?_⟩
  · rw [map_mul,map_mul,hp,hr]; ring
  intro t ht
  obtain ⟨hq',hp'⟩ := H t ht
  obtain ⟨hs',hr'⟩ := J t ht
  rw [map_mul,map_mul,hp',hr']
  exact ⟨mul_ne_zero hq' hs',by ring⟩

theorem pow (h : Good V e x a u) (n : ℕ) : Good V e x (a^n) (fun t => u t ^ n) := by
  induction n with
  | zero => simpa only [pow_zero, map_one] using (scalar (V := V) (e := e) (x := x) 1)
  | succ n ih => simp only [pow_succ]; exact ih.mul h

theorem inv (h : Good V e x a u) (ha : a ≠ 0) (hu : ∀ t ∈ V, u t ≠ 0) :
    Good V e x a⁻¹ (fun t => (u t)⁻¹) := by
  obtain ⟨P,Q,hq,hp,H⟩ := h
  refine ⟨Q,P,hp.symm ▸ mul_ne_zero ha hq,by rw [hp, inv_mul_cancel_left₀ ha],?_⟩
  intro t ht
  obtain ⟨hq',hp'⟩ := H t ht
  rw [hp',inv_mul_cancel_left₀ (hu t ht)]
  exact ⟨mul_ne_zero (hu t ht) hq',rfl⟩

theorem zpow (h : Good V e x a u) (ha : a ≠ 0) (hu : ∀ t ∈ V, u t ≠ 0) (n : ℤ) :
    Good V e x (a ^ n) (fun t => u t ^ n) := by
  cases n with
  | ofNat n => simp only [Int.ofNat_eq_natCast, zpow_natCast]; exact h.pow n
  | negSucc n =>
    simp only [zpow_negSucc, ← inv_pow]
    exact (h.inv ha hu).pow _

theorem sum {f : α → F} {g : α → β → ℂ} (h : ∀ i, Good V e x (f i) (g i)) (s : Finset α) :
    Good V e x (∑ i ∈ s, f i) (fun t => ∑ i ∈ s, g i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (scalar (V := V) (e := e) (x := x) 0)
  | insert i s hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

theorem prod {f : α → F} {g : α → β → ℂ} (h : ∀ i, Good V e x (f i) (g i)) (s : Finset α) :
    Good V e x (∏ i ∈ s, f i) (fun t => ∏ i ∈ s, g i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (scalar (V := V) (e := e) (x := x) 1)
  | insert i s hi ih => simp only [Finset.prod_insert hi]; exact (h i).mul ih

theorem zero_iff (h : Good V e x a u) (hx : Realizes (e '' V) x) :
    a = 0 ↔ ∀ t ∈ V, u t = 0 := by
  obtain ⟨P,Q,hq,hp,H⟩ := h
  have he := hx P
  rw [hp, mul_eq_zero, or_iff_left hq, Set.forall_mem_image] at he
  rw [he]
  exact forall_congr' fun t => forall_congr' fun ht => by
    rw [(H t ht).2, mul_eq_zero, or_iff_left (H t ht).1]

theorem poly {y : α → F} {g : β → α → ℂ}
    (h : ∀ i, Good V e x (y i) (fun t => g t i)) (P : MvPolynomial α ℂ) :
    Good V e x (aeval y P) (fun t => eval (g t) P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [aeval_C, eval_C]; exact scalar c
  | add P Q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X P i hp => simp only [map_mul, aeval_X, eval_X]; exact hp.mul (h i)

theorem project {y : α → F} {g : β → α → ℂ}
    (h : ∀ i, Good V e x (y i) (fun t => g t i))
    (hx : Realizes (e '' V) x) : Realizes (g '' V) y := by
  intro P
  rw [(poly h P).zero_iff hx, Set.forall_mem_image]

end Good
end SEAC.Geo
