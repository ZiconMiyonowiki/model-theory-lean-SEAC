import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Exponential

/-!
# Zilber 普通 EAC 的两种表述

在 Lean 4.36.0 与 Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 下检查。
本文件在任意具备该版本 Mathlib 的项目里可以独立运行。

* `CheckEAC.audit` 证明 `IdealEAC ↔ PointEAC`，不假设或证明 EAC 本身。
* `PointEAC` 以复点集表述。不可约性用消失理想为素理想表示，
  环面内相对闭性用取消失理想再取环面内零集恢复原集合表示。
  维数按仿射闭包的坐标环 Krull 维数计算。矩阵取满行秩整数矩阵。
* `check_kernel` 说明原题面的拉回核正好是同步像的消失理想。
* 参考 Aslanyan–Gallinaro, §3.2, https://arxiv.org/abs/2409.12860
  该文采用有理子空间的商映射，本文件未另行形式化商群表述。
* 本文件与本机 EAC21 工程无依赖。左变量为加法坐标，右变量为乘法坐标。

Source of the OMA definitions and the proposition used in `IdealEAC`:
https://github.com/lefttosolve2/open-math-agents/blob/main/statements/wpc-exponential-closedness.lean
Git blob ca09126e3e18597b0ce5b48bc68337dff8a1fc4e. Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5).
Apache License 2.0, reproduced below. The original imports were narrowed,
the statement was extracted as a proposition without the placeholder proof,
and the point-set definitions and equivalence proofs were added.
-/

namespace OMA.S_wpc_exponential_closedness

/-- Polynomial ring `ℂ[x₁, ..., xₙ, y₁, ..., yₙ]`. -/
abbrev PolyRing (n : ℕ) := MvPolynomial (Fin n ⊕ Fin n) ℂ

/-- A prime ideal `I` in `ℂ[x, y]` is additively free if no nonzero `ℤ`-linear combination
of the `x_i` is constant modulo `I`. -/
def IsAdditivelyFree {n : ℕ} (I : Ideal (PolyRing n)) : Prop :=
  ∀ (m : Fin n → ℤ) (c : ℂ),
    (∑ i : Fin n, MvPolynomial.C (m i : ℂ) * MvPolynomial.X (Sum.inl i)) - MvPolynomial.C c ∈ I →
    m = 0

/-- A prime ideal `I` in `ℂ[x, y]` is multiplicatively free if no nontrivial Laurent
monomial relation `∏_{m_i ≥ 0} y_i^{m_i} = c * ∏_{m_i < 0} y_i^{-m_i}` (`c ≠ 0`) lies in `I`. -/
def IsMultiplicativelyFree {n : ℕ} (I : Ideal (PolyRing n)) : Prop :=
  ∀ (m : Fin n → ℤ) (c : ℂ),
    c ≠ 0 →
    (∏ i : Fin n, MvPolynomial.X (Sum.inr i) ^ (m i).toNat) -
      MvPolynomial.C c * (∏ i : Fin n, MvPolynomial.X (Sum.inr i) ^ (-m i).toNat) ∈ I →
    m = 0

/-- The ring homomorphism `ℂ[u₁, ..., u_k, v₁, ..., v_k] → Localization.Away (∏ y_i)` (modulo `I`)
corresponding to the map `(x, y) ↦ (M x, y^M)`. -/
noncomputable def matrixPullback {n k : ℕ} (I : Ideal (PolyRing n))
    (M : Matrix (Fin k) (Fin n) ℤ) :
    PolyRing k →+* Localization.Away (Ideal.Quotient.mk I (∏ i : Fin n, MvPolynomial.X (Sum.inr i))) :=
  let yProd : PolyRing n ⧸ I := Ideal.Quotient.mk I (∏ i : Fin n, MvPolynomial.X (Sum.inr i))
  let toLoc : PolyRing n →+* Localization.Away yProd :=
    (algebraMap (PolyRing n ⧸ I) (Localization.Away yProd)).comp (Ideal.Quotient.mk I)
  MvPolynomial.eval₂Hom (toLoc.comp MvPolynomial.C) (fun idx =>
    match idx with
    | Sum.inl r =>
        ∑ j : Fin n, toLoc (MvPolynomial.C (M r j : ℂ) * MvPolynomial.X (Sum.inl j))
    | Sum.inr r =>
        (∏ j : Fin n, toLoc (MvPolynomial.X (Sum.inr j)) ^ (M r j).toNat) *
          (IsLocalization.Away.invSelf yProd) ^ (∑ j : Fin n, (-M r j).toNat) *
          (∏ j : Fin n, toLoc (∏ l : Fin n, if l = j then 1 else MvPolynomial.X (Sum.inr l)) ^ (-M r j).toNat))

/-- `I` is rotund if for every `1 ≤ k ≤ n` and every `k × n` integer matrix `M` of rank `k`,
the image of `V(I)` under `(x, y) ↦ (M x, y^M)` has Zariski dimension at least `k`. -/
def IsRotund {n : ℕ} (I : Ideal (PolyRing n)) : Prop :=
  ∀ (k : ℕ) (M : Matrix (Fin k) (Fin n) ℤ),
    1 ≤ k →
    (M.map (Int.castRingHom ℚ)).rank = k →
    (k : WithBot ℕ∞) ≤ ringKrullDim (PolyRing k ⧸ RingHom.ker (matrixPullback I M))

end OMA.S_wpc_exponential_closedness

open OMA.S_wpc_exponential_closedness
open MvPolynomial
noncomputable section
namespace CheckEAC

variable {n k : ℕ}

theorem power_split (y : ℂ) (hy : y ≠ 0) (m : ℤ) :
    y ^ m.toNat * (y⁻¹) ^ (-m).toNat = y ^ m := by
  rw [inv_pow, ← div_eq_mul_inv, ← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ hy]
  congr 1
  omega

theorem check_laurent (y : Fin n → ℂ) (hy : ∀ j, y j ≠ 0) (m : Fin n → ℤ) (u : ℂ)
    (hu : (∏ j, y j) * u = 1) :
    (∏ j, y j ^ (m j).toNat) * u ^ (∑ j, (-m j).toNat) *
      (∏ j, (∏ l : Fin n, if l = j then (1 : ℂ) else y l) ^ (-m j).toNat) =
      ∏ j, y j ^ m j := by
  have hinv (j : Fin n) : u * (∏ l : Fin n, if l = j then (1 : ℂ) else y l) = (y j)⁻¹ := by
    apply mul_left_cancel₀ (hy j)
    have hp : y j * (∏ l : Fin n, if l = j then (1 : ℂ) else y l) = ∏ l, y l := by
      calc
        _ = (∏ l, if l = j then y l else (1 : ℂ)) *
            (∏ l : Fin n, if l = j then (1 : ℂ) else y l) := by rw [Fintype.prod_ite_eq']
        _ = _ := by
          rw [← Finset.prod_mul_distrib]
          apply Finset.prod_congr rfl
          intro l _
          by_cases h : l = j <;> simp [h]
    rw [mul_inv_cancel₀ (hy j), mul_left_comm, hp, mul_comm, hu]
  rw [← Finset.prod_pow_eq_pow_sum, mul_assoc, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  rw [← mul_pow, hinv, power_split _ (hy _)]

theorem check_rank (M : Matrix (Fin k) (Fin n) ℤ) :
    (M.map (Int.castRingHom ℚ)).rank = k ↔
      LinearIndependent ℚ (fun r j => (M r j : ℚ)) := by
  rw [Matrix.rank_eq_finrank_span_row, linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
  exact eq_comm

abbrev Pt (n : ℕ) := Fin n ⊕ Fin n → ℂ
abbrev Y (n : ℕ) : PolyRing n := ∏ i : Fin n, X (Sum.inr i)
def points (I : Ideal (PolyRing n)) : Set (Pt n) :=
  {p | (∀ f ∈ I, eval p f = 0) ∧ (∀ j, p (Sum.inr j) ≠ 0)}
def imagePoint (M : Matrix (Fin k) (Fin n) ℤ) (p : Pt n) : Pt k :=
  Sum.elim (fun i => ∑ j, (M i j : ℂ) * p (Sum.inl j))
    (fun i => ∏ j, p (Sum.inr j) ^ M i j)

/-- 由零点定理与素性，在去掉乘法坐标为零的边界后仍恢复同一个素理想。 -/
theorem van_points (I : Ideal (PolyRing n)) (hI : I.IsPrime) (hY : Y n ∉ I) :
    vanishingIdeal ℂ (points I) = I := by
  ext f
  constructor
  · intro hf
    have hh : Y n * f ∈ vanishingIdeal ℂ (zeroLocus ℂ I) := by
      intro p hp
      rw [aeval_eq_eval, map_mul]
      by_cases ht : ∀ j, p (Sum.inr j) ≠ 0
      · have h := hf p ⟨fun g hg => by simpa only [aeval_eq_eval] using hp g hg,ht⟩
        rw [aeval_eq_eval] at h
        rw [h, mul_zero]
      · push Not at ht
        obtain ⟨j,hj⟩ := ht
        rw [show eval p (Y n) = 0 by
          simp only [Y, map_prod, eval_X]
          exact Finset.prod_eq_zero (Finset.mem_univ j) hj, zero_mul]
    rw [MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := ℂ) I] at hh
    exact (hI.mem_or_mem hh).resolve_left hY
  · intro hf p hp
    rw [aeval_eq_eval]
    exact hp.1 f hf

abbrev QuotY (I : Ideal (PolyRing n)) := Ideal.Quotient.mk I (Y n)
abbrev Loc (I : Ideal (PolyRing n)) := Localization.Away (QuotY I)
abbrev intoLoc (I : Ideal (PolyRing n)) : PolyRing n →+* Loc I :=
  (algebraMap (PolyRing n ⧸ I) (Loc I)).comp (Ideal.Quotient.mk I)

theorem evalLoc (I : Ideal (PolyRing n)) (p : Pt n) (hp : p ∈ points I) :
    ∃ e : Loc I →+* ℂ, ∀ f, e (intoLoc I f) = eval p f := by
  let g := Ideal.Quotient.lift I (eval p) hp.1
  have h : IsUnit (g (QuotY I)) := by
    change IsUnit (eval p (Y n))
    simp only [Y, map_prod, eval_X, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => hp.2 j
  exact ⟨IsLocalization.Away.lift (QuotY I) h,
    fun f => IsLocalization.Away.lift_eq (QuotY I) h (Ideal.Quotient.mk I f)⟩

theorem check_pull (I : Ideal (PolyRing n)) (M : Matrix (Fin k) (Fin n) ℤ)
    (p : Pt n) (hp : p ∈ points I) (e : Loc I →+* ℂ)
    (he : ∀ f, e (intoLoc I f) = eval p f) :
    e.comp (matrixPullback I M) = eval (imagePoint M p) := by
  have hu : (∏ j, p (Sum.inr j)) * e (IsLocalization.Away.invSelf (QuotY I)) = 1 := by
    rw [show (∏ j, p (Sum.inr j)) = e (intoLoc I (Y n)) by
      rw [he]; simp only [Y,map_prod,eval_X], ← map_mul]
    change e (algebraMap _ (Loc I) (QuotY I) * _) = _
    rw [IsLocalization.Away.mul_invSelf, map_one]
  apply MvPolynomial.ringHom_ext
  · intro c
    rw [RingHom.comp_apply, eval_C]
    unfold matrixPullback
    dsimp only
    rw [eval₂Hom_C]
    change e (intoLoc I (C c)) = c
    rw [he, eval_C]
  · intro i
    rw [RingHom.comp_apply, eval_X]
    unfold matrixPullback
    dsimp only
    rw [eval₂Hom_X']
    cases i with
    | inl r =>
      change e (∑ j : Fin n, intoLoc I (C (M r j : ℂ) * X (Sum.inl j))) = _
      simp only [map_sum, he, map_mul, eval_C, eval_X, imagePoint, Sum.elim_inl]
    | inr r =>
      change e ((∏ j : Fin n, intoLoc I (X (Sum.inr j)) ^ (M r j).toNat) *
          (IsLocalization.Away.invSelf (QuotY I)) ^ (∑ j : Fin n, (-M r j).toNat) *
          (∏ j : Fin n, intoLoc I (∏ l : Fin n, if l = j then 1 else X (Sum.inr l)) ^ (-M r j).toNat)) = _
      simp only [map_mul e, map_prod e, map_pow e, he, eval_X, map_prod (eval p), apply_ite (eval p), map_one]
      exact check_laurent (fun j => p (Sum.inr j)) hp.2 (M r) _ hu

/-- 同步像的消失理想等于拉回同态的核。 -/
theorem check_kernel (I : Ideal (PolyRing n)) (hI : I.IsPrime) (hY : Y n ∉ I)
    (M : Matrix (Fin k) (Fin n) ℤ) :
    RingHom.ker (matrixPullback I M) = vanishingIdeal ℂ (imagePoint M '' points I) := by
  ext f
  rw [RingHom.mem_ker]
  constructor
  · rintro hf _ ⟨p,hp,rfl⟩
    obtain ⟨e,he⟩ := evalLoc I p hp
    rw [aeval_eq_eval, ← check_pull I M p hp e he, RingHom.comp_apply, hf, map_zero]
  · intro hf
    obtain ⟨d,a,ha⟩ := IsLocalization.Away.surj (QuotY I) (matrixPullback I M f)
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective a
    have hb : b ∈ vanishingIdeal ℂ (points I) := by
      intro p hp
      obtain ⟨e,he⟩ := evalLoc I p hp
      have hv := hf _ (Set.mem_image_of_mem (imagePoint M) hp)
      rw [aeval_eq_eval, ← check_pull I M p hp e he, RingHom.comp_apply] at hv
      rw [aeval_eq_eval, ← he]
      change e (algebraMap _ (Loc I) (Ideal.Quotient.mk I b)) = 0
      rw [← ha, map_mul, hv, zero_mul]
    rw [van_points I hI hY] at hb
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hb, map_zero] at ha
    exact ((IsLocalization.Away.algebraMap_isUnit (S := Loc I) (QuotY I)).pow d).mul_left_eq_zero.mp ha

def addFree (V : Set (Pt n)) : Prop :=
  ∀ (m : Fin n → ℤ) (c : ℂ), (∀ p ∈ V, ∑ i, (m i : ℂ) * p (Sum.inl i) = c) → m = 0

def mulFree (V : Set (Pt n)) : Prop :=
  ∀ (m : Fin n → ℤ) (c : ℂ), (∀ p ∈ V, ∏ i, p (Sum.inr i) ^ m i = c) → m = 0

def dimCl {k : ℕ} (A : Set (Pt k)) := ringKrullDim (PolyRing k ⧸ vanishingIdeal ℂ A)

def rotund (V : Set (Pt n)) : Prop :=
  ∀ (k : ℕ) (M : Matrix (Fin k) (Fin n) ℤ), 1 ≤ k →
    LinearIndependent ℚ (fun r j => (M r j : ℚ)) →
    (k : WithBot ℕ∞) ≤ dimCl (imagePoint M '' V)

theorem mem_iff (I : Ideal (PolyRing n)) (hI : I.IsPrime) (hY : Y n ∉ I) (f : PolyRing n) :
    f ∈ I ↔ ∀ p ∈ points I, eval p f = 0 := by
  calc
    f ∈ I ↔ f ∈ vanishingIdeal ℂ (points I) := by rw [van_points I hI hY]
    _ ↔ _ := by simp only [mem_vanishingIdeal_iff, aeval_eq_eval]

theorem nonempty_points (I : Ideal (PolyRing n)) (hI : I.IsPrime) (hY : Y n ∉ I) :
    (points I).Nonempty := by
  by_contra hn
  apply hY
  exact (mem_iff I hI hY _).mpr fun p hp => (hn ⟨p,hp⟩).elim

theorem check_add (I : Ideal (PolyRing n)) (hI : I.IsPrime) (hY : Y n ∉ I) :
    IsAdditivelyFree I ↔ addFree (points I) := by
  unfold IsAdditivelyFree addFree
  simp only [mem_iff I hI hY, map_sub, map_sum, map_mul, eval_X, eval_C, sub_eq_zero]

theorem clear (y : Fin n → ℂ) (hy : ∀ j, y j ≠ 0) (m : Fin n → ℤ) (c : ℂ) :
    (∏ i, y i ^ (m i).toNat) = c * ∏ i, y i ^ (-m i).toNat ↔
    (∏ i, y i ^ m i) = c := by
  have hd : (∏ i, y i ^ (-m i).toNat) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (hy j)
  rw [← div_eq_iff hd, div_eq_mul_inv, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  have hs (j : Fin n) : y j ^ (m j).toNat * (y j ^ (-m j).toNat)⁻¹ = y j ^ m j := by
    rw [← inv_pow]
    exact power_split _ (hy j) _
  simp only [hs]

theorem check_mul (I : Ideal (PolyRing n)) (hI : I.IsPrime) (hY : Y n ∉ I) :
    IsMultiplicativelyFree I ↔ mulFree (points I) := by
  unfold IsMultiplicativelyFree mulFree
  simp only [mem_iff I hI hY, map_sub, map_prod, map_mul, map_pow, eval_X, eval_C, sub_eq_zero]
  constructor
  · intro h m c hc
    obtain ⟨p,hp⟩ := nonempty_points I hI hY
    have hne : c ≠ 0 := by
      rw [← hc p hp]
      exact Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hp.2 i)
    exact h m c hne fun q hq =>
      (clear (fun i => q (Sum.inr i)) hq.2 m c).mpr (hc q hq)
  · intro h m c _ hc
    exact h m c fun q hq => (clear (fun i => q (Sum.inr i)) hq.2 m c).mp (hc q hq)

theorem check_rotund (I : Ideal (PolyRing n)) (hI : I.IsPrime) (hY : Y n ∉ I) :
    IsRotund I ↔ rotund (points I) := by
  have hd (k : ℕ) (M : Matrix (Fin k) (Fin n) ℤ) :
      ringKrullDim (PolyRing k ⧸ RingHom.ker (matrixPullback I M)) =
      dimCl (imagePoint M '' points I) :=
    congrArg (fun J : Ideal (PolyRing k) => ringKrullDim (PolyRing k ⧸ J)) (check_kernel I hI hY M)
  constructor
  · intro h k M hk hr
    rw [← hd k M]
    exact h k M hk ((check_rank M).mpr hr)
  · intro h k M hk hr
    rw [hd k M]
    exact h k M hk ((check_rank M).mp hr)

def graphPt (z : Fin n → ℂ) : Pt n := Sum.elim z (fun i => Complex.exp (z i))

/-- 以非空、环面内相对闭、不可约的复点集表述 EAC。 -/
def PointEAC : Prop := ∀ (n : ℕ), 0 < n → ∀ V : Set (Pt n), V.Nonempty →
  (vanishingIdeal ℂ V).IsPrime → points (vanishingIdeal ℂ V) = V →
  addFree V → mulFree V → rotund V → ∃ z : Fin n → ℂ, graphPt z ∈ V

/-- OMA 原主声明的命题部分。此处没有假设该命题成立。 -/
def IdealEAC : Prop :=
    ∀ (n : ℕ) (I : Ideal (PolyRing n)),
      I.IsPrime →
      (∏ i : Fin n, MvPolynomial.X (Sum.inr i)) ∉ I →
      IsAdditivelyFree I →
      IsMultiplicativelyFree I →
      IsRotund I →
      ∃ z : Fin n → ℂ,
        ∀ p ∈ I, MvPolynomial.eval (Sum.elim z (fun i => Complex.exp (z i))) p = 0

/-- 两个命题等价。逆向证明同时处理原题面多出的零维指标。 -/
theorem audit : IdealEAC ↔ PointEAC := by
  constructor
  · intro h n _ V hV hi hv ha hm hr
    let I := vanishingIdeal ℂ V
    have hy : Y n ∉ I := by
      obtain ⟨p,hp⟩ := hV
      have ht : p ∈ points I := by rw [show points I = V from hv]; exact hp
      intro hbad
      have hz := ht.1 _ hbad
      simp only [Y,map_prod,eval_X] at hz
      exact (Finset.prod_ne_zero_iff.mpr fun i _ => ht.2 i) hz
    have hpts : points I = V := hv
    obtain ⟨z,hz⟩ := h n I hi hy
      ((check_add I hi hy).mpr (hpts.symm ▸ ha : addFree (points I)))
      ((check_mul I hi hy).mpr (hpts.symm ▸ hm : mulFree (points I)))
      ((check_rotund I hi hy).mpr (hpts.symm ▸ hr : rotund (points I)))
    exact ⟨z,hpts ▸ (show graphPt z ∈ points I from ⟨hz,fun i => Complex.exp_ne_zero _⟩)⟩
  · intro h n I hi hy ha hm hr
    have hn := nonempty_points I hi hy
    by_cases hpos : 0 < n
    · have he := van_points I hi hy
      obtain ⟨z,hz⟩ := h n hpos (points I) hn (by rw [he]; exact hi) (by rw [he])
        ((check_add I hi hy).mp ha) ((check_mul I hi hy).mp hm) ((check_rotund I hi hy).mp hr)
      exact ⟨z,hz.1⟩
    · have : n = 0 := by omega
      subst n
      obtain ⟨p,hp⟩ := hn
      have he : graphPt (n := 0) 0 = p := by
        funext i
        cases i with
        | inl j => exact Fin.elim0 j
        | inr j => exact Fin.elim0 j
      exact ⟨0, (show graphPt (n := 0) 0 ∈ points I from he.symm ▸ hp).1⟩

#print axioms check_kernel
#print axioms audit
end CheckEAC
end

/-

                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/
