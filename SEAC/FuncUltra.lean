import SEAC.FuncPoly
import Mathlib.Order.Filter.FilterProduct
import Mathlib.Order.Filter.Ultrafilter.Basic

/-! A single nonprincipal ultrapower suffices to prove the uniform bounds.
Every polynomial encountered has standard finite degree. -/

open Polynomial
noncomputable section
namespace SEAC.Func

open Filter

abbrev HField := Germ (hyperfilter ℕ : Filter ℕ) ℂ

def germ : (ℕ → ℂ) →+* HField := Germ.coeRingHom _

def fixC : ℂ →+* HField := germ.comp (Pi.constRingHom ℕ ℂ)

lemma germ_eq {x y : ℕ → ℂ} :
    germ x = germ y ↔ ∀ᶠ n in hyperfilter ℕ, x n = y n :=
  Germ.coe_eq

lemma germ_zero {x : ℕ → ℂ} :
    germ x = 0 ↔ ∀ᶠ n in hyperfilter ℕ, x n = 0 := by
  rw [← map_zero germ, germ_eq]
  rfl

lemma germ_ne_zero {x : ℕ → ℂ} :
    germ x ≠ 0 ↔ ∀ᶠ n in hyperfilter ℕ, x n ≠ 0 := by
  rw [Ne, germ_zero, ← Ultrafilter.eventually_not]

lemma germ_array {d : ℕ} (a : Fin d → ℕ → ℂ) (x : ℕ → ℂ) :
    germ (fun n => ∑ i, a i n * x n ^ i.val) =
      ∑ i, germ (a i) * germ x ^ i.val := by
  have hz : (fun n => ∑ i, a i n * x n ^ i.val) =
      ∑ i, a i * x ^ i.val := by
    ext n
    simp
  rw [hz, map_sum]
  simp only [map_mul, map_pow]

lemma germ_array_zero {d : ℕ} {a : Fin d → ℕ → ℂ} {x : ℕ → ℂ}
    (hn : ∃ i, germ (a i) ≠ 0)
    (hz : ∑ i, germ (a i) * germ x ^ i.val = 0) :
    ∀ᶠ n in hyperfilter ℕ, (∃ i, a i n ≠ 0) ∧ ∑ i, a i n * x n ^ i.val = 0 := by
  obtain ⟨i, hi⟩ := hn
  rw [← germ_array, germ_zero] at hz
  exact ((germ_ne_zero.mp hi).and hz).mono fun _ h => ⟨⟨i, h.1⟩, h.2⟩

/-- The internal field of sequences with values in K. -/
def starField (K : Subfield ℂ) : Subfield HField where
  carrier := {z | ∃ a : ℕ → K, germ (fun n => (a n : ℂ)) = z}
  zero_mem' := ⟨fun _ => 0, map_zero germ⟩
  one_mem' := ⟨fun _ => 1, map_one germ⟩
  add_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨fun n => a n + b n, map_add germ (fun n => (a n : ℂ)) (fun n => (b n : ℂ))⟩
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨fun n => a n * b n, map_mul germ (fun n => (a n : ℂ)) (fun n => (b n : ℂ))⟩
  neg_mem' := by
    rintro _ ⟨a, rfl⟩
    exact ⟨fun n => -a n, map_neg germ (fun n => (a n : ℂ))⟩
  inv_mem' := by
    rintro _ ⟨a, rfl⟩
    exact ⟨fun n => (a n)⁻¹, rfl⟩

lemma fix_mem_star {K : Subfield ℂ} {c : ℂ} (hc : c ∈ K) :
    fixC c ∈ starField K := ⟨fun _ => ⟨c,hc⟩, rfl⟩

lemma germ_mem_star {K : Subfield ℂ} {x : ℕ → ℂ} :
    germ x ∈ starField K ↔ ∀ᶠ n in hyperfilter ℕ, x n ∈ K := by
  classical
  constructor
  · rintro ⟨a, ha⟩
    filter_upwards [germ_eq.mp ha] with n hn
    rw [← hn]
    exact (a n).2
  · intro h
    refine ⟨fun n => if hh : x n ∈ K then ⟨x n, hh⟩ else 0, germ_eq.mpr ?_⟩
    filter_upwards [h] with n hn
    simp [hn]

lemma ac_germ {K : Subfield HField} {x : ℕ → ℂ} (hx : germ x ∈ ac K) :
    ∃ d : ℕ, ∃ a : Fin d → K, (∃ i, (a i : HField) ≠ 0) ∧
      ∑ i, (a i : HField) * germ x ^ i.val = 0 := by
  obtain ⟨d,a,⟨i,hi⟩,hz⟩ := extract (mem_ac.mp hx)
  exact ⟨d, a, ⟨i, fun he => hi (Subtype.ext he)⟩, hz⟩

lemma ac_star {K : Subfield ℂ} {x : ℕ → ℂ} (hx : germ x ∈ ac (starField K)) :
    ∀ᶠ n in hyperfilter ℕ, x n ∈ ac K := by
  obtain ⟨d,a,hn,hz⟩ := ac_germ hx
  choose b hb using (fun i => (a i).2 : ∀ i, ∃ b : ℕ → K, germ (fun n => (b n : ℂ)) = a i)
  let c := fun i n => (b i n : ℂ)
  have hc (i) : germ (c i) = a i := hb i
  simp_rw [← hc] at hn hz
  filter_upwards [germ_array_zero hn hz] with n h
  exact ac_of_array (a := fun i => c i n) (fun i => (b i n).2) h.1 h.2

lemma ac_star_fixed {K : Subfield ℂ} {t : ℂ} (ht : fixC t ∈ ac (starField K)) :
    t ∈ ac K :=
  (ac_star (x := fun _ => t) ht).exists.choose_spec

end SEAC.Func
