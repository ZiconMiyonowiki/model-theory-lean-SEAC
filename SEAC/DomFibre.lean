import SEAC.DomSlice

/-!
# Polynomially bounded holomorphic branches inside the given variety
-/
noncomputable section
namespace SEAC.Dom
open Filter Topology Set EAC21 MvPolynomial
open scoped Classical BigOperators
variable {ι σ : Type} [Fintype ι] [Fintype σ]

open EAC21.Separating

variable {V : Set (Ambient ι)} {P : AmbientPoly ι} {a : Aff ι}

/-- The test also keeps all solutions inside the open torus. -/
def torusTest (P : AmbientPoly ι) : AmbientPoly ι := P * ∏ i : ι, X (Sum.inl i)

theorem torusTest_iff (P : AmbientPoly ι) (w : Ambient ι) :
    eval (coords w) (torusTest P) ≠ 0 ↔ polyAt P w ≠ 0 ∧ w.2 ∈ torus ι := by
  simp only [torusTest,map_mul,map_prod,eval_X,mul_ne_zero_iff,Finset.prod_ne_zero_iff,
    Finset.mem_univ,forall_const]
  rfl

theorem torusTest_ne (hc : ClosedIn V (univ ×ˢ torus ι))
    (hp : ∃ p ∈ V, polyAt P p ≠ 0) : torusTest P ∉ idealOf V := by
  obtain ⟨p,hp,hP⟩ := hp
  exact notMem_vanishing_iff.mpr ⟨_,mem_image_of_mem _ hp,
    (torusTest_iff P p).mpr ⟨hP,(hc.1 hp).2⟩⟩

variable {F : Family (idealOf V)}

omit [Fintype ι] in
theorem good_start (F : Family (idealOf V)) {D : MvPolynomial F.free ℂ} (hD : D ≠ 0) :
    ∃ w ∈ V, F.project (coords w) ∈ principal D := by
  have hn : rename Subtype.val D ∉ idealOf V := by
    intro h
    apply hD
    apply rename_injective (Subtype.val : F.free → ι ⊕ ι) Subtype.val_injective
    rw [map_zero]
    exact independent_iff.mp F.indep _ (coe_vars_subset_iff.mpr ⟨D,rfl⟩) h
  obtain ⟨_,⟨w,hw,rfl⟩,he⟩ := notMem_vanishing_iff.mp hn
  rw [eval_rename] at he
  exact ⟨w,hw,he⟩

theorem ratio_bounds (H : Projection F (torusTest P)) (a : Aff ι) :
    ∃ d : ℕ, ∀ R : ℝ, 2 ≤ R → ∀ w ∈ tube F H.D R, ∀ i : ι,
      ‖w (Sum.inl i) / a i‖ ≤ R ^ d ∧ ‖(w (Sum.inl i) / a i)⁻¹‖ ≤ R ^ d := by
  let T := tube F H.D
  let f (w : Aff (ι ⊕ ι)) (i : ι) := w (Sum.inl i) / a i
  have hf : PowBound T f := by
    apply PowBound.pi
    intro i
    have hw : PowBound T (fun w => w (Sum.inl i)) := by
      obtain ⟨d,hd⟩ := H.bounded
      exact ⟨d,fun R hR w hm => (norm_le_pi_norm _ _).trans (hd R hR w hm)⟩
    simp only [f,div_eq_mul_inv]
    exact hw.mul (PowBound.const T _)
  have hi : PowBound T (fun w i => (f w i)⁻¹) := by
    apply PowBound.pi
    intro i
    have hd : (X (Sum.inl i) : AmbientPoly ι) ∣ torusTest P :=
      (Finset.dvd_prod_of_mem (fun j : ι => (X (Sum.inl j) : AmbientPoly ι))
        (Finset.mem_univ i)).trans (dvd_mul_left _ _)
    have hb := H.inv_bound _ hd
    simp only [eval_X] at hb
    simp only [f,div_eq_mul_inv,mul_inv_rev,inv_inv]
    exact (PowBound.const T _).mul hb
  obtain ⟨d,hd⟩ := hf
  obtain ⟨e,he⟩ := hi
  refine ⟨max d e,fun R hR w hw i => ?_⟩
  exact ⟨(norm_le_pi_norm (f w) i).trans ((hd R hR w hw).trans
      (pow_le_pow_right₀ (by linarith) (le_max_left _ _))),
    (norm_le_pi_norm (fun j => (f w j)⁻¹) i).trans ((he R hR w hw).trans
      (pow_le_pow_right₀ (by linarith) (le_max_right _ _)))⟩


/-- A polynomially bounded lift of the additive coordinates to the smooth
locus, with both the chosen test and all torus coordinates nonvanishing.
The functions are divided by the given torus translation. -/
def Branch (V : Set (Ambient ι)) (a : Aff ι) (P : AmbientPoly ι) (U : Set (Aff ι))
    (B : ℝ) (f : Aff ι → Aff ι) : Prop :=
  AnalyticOnNhd ℂ f U ∧ ∀ x ∈ U,
    SmoothPoint V (x,a * f x) ∧ polyAt P (x,a * f x) ≠ 0 ∧ f x ∈ torus ι ∧
    ∀ i, ‖f x i‖ ≤ B ∧ ‖(f x i)⁻¹‖ ≤ B

/-- One common analytic branch over any convex open part of the good
locus, with a pointwise polynomial growth estimate. -/
theorem general_lift (hc : ClosedIn V (univ ×ˢ torus ι)) (h : (idealOf V).IsPrime)
    (hd : Dominates univ V) (ha : a ∈ torus ι) (hp : ∃ p ∈ V, polyAt P p ≠ 0) :
    ∃ (A : MvPolynomial ι ℂ) (d : ℕ) (F : Family (idealOf V)) (y : Aff ι) (R₀ : ℝ),
      A ≠ 0 ∧ ∀ U : Set (Aff ι), IsOpen U → U.Nonempty → Convex ℝ U →
        (∀ x ∈ U, eval x A ≠ 0) → ∃ f : Aff ι → Aff ι, AnalyticOnNhd ℂ f U ∧
          ∀ x ∈ U, SmoothPoint V (x,a * f x) ∧ polyAt P (x,a * f x) ≠ 0 ∧ f x ∈ torus ι ∧
            (∃ w, F.project w = specialize F.free y x ∧ F.system w = 0 ∧ eval w F.jac ≠ 0 ∧
              ∀ i, f x i = w (Sum.inl i) / a i) ∧
            ∀ R : ℝ, R₀ ≤ R → ‖x‖ ≤ R → ‖(eval x A)⁻¹‖ ≤ R →
              ∀ i, ‖f x i‖ ≤ R ^ d ∧ ‖(f x i)⁻¹‖ ≤ R ^ d := by
  obtain ⟨F,hF⟩ := choose_projection hd
  obtain ⟨H,hr⟩ := regular_projection F (torusTest_ne hc hp)
  obtain ⟨p,hm,hD⟩ := good_start F H.nonzero
  obtain ⟨A,hA⟩ := specialize_poly p.2 H.D
  have hAn : A ≠ 0 := by
    intro he
    apply hD
    exact (hA p.1).symm.trans (by rw [he,map_zero])
  obtain ⟨d,hb⟩ := ratio_bounds H a
  refine ⟨A,d,F,p.2,max 2 ‖p.2‖,hAn,?_⟩
  intro U ho hn hcv hU
  have hm' : coords p ∈ zeroLocus ℂ (idealOf V) :=
    (locus_iff hc _ (hc.1 hm).2).mp hm
  have hu : MapsTo (specialize F.free p.2) U (principal H.D) := by
    intro x hx
    change eval (specialize F.free p.2 x) H.D ≠ 0
    rw [← hA]
    exact hU x hx
  obtain ⟨g,hg,hl⟩ := H.lift hr hm' hD ho hn hcv (fun x _ => analytic_specialize _ _ x) hu
  let f (x : Aff ι) (i : ι) := g x (Sum.inl i) / a i
  refine ⟨f,?_,?_⟩
  · intro x hx
    apply analyticAt_pi_iff.mpr
    intro i
    simp only [div_eq_mul_inv]
    exact (analyticAt_pi_iff.mp (hg x hx) (Sum.inl i)).mul analyticAt_const
  intro x hx
  obtain ⟨hgz,he⟩ := hl x hx
  have hgm : F.project (g x) ∈ principal H.D := by rw [he]; exact hu hx
  have hh : coords (x,a * f x) = g x := by
    have he' : a * f x = g x ∘ Sum.inl := funext fun i => by
      change a i * (g x (Sum.inl i) / a i) = g x (Sum.inl i)
      rw [mul_div_cancel₀ _ (ha i)]
    rw [he']
    exact recover_first hF p.2 x (g x) he
  have hn' := H.nonvanishing hgz hgm
  rw [← hh,torusTest_iff] at hn'
  refine ⟨smooth_of_project hc hr _ hn'.2 (by rwa [hh]) (by rwa [hh]),hn'.1,?_,?_,?_⟩
  · intro i
    exact right_ne_zero_of_mul (hn'.2 i)
  · exact ⟨g x,he,system_zero hgz F,(hr _ hgz hgm).1,fun _ => rfl⟩
  · intro R hR0 hnorm hinv
    obtain ⟨hR,hRp⟩ := max_le_iff.mp hR0
    apply hb R hR (g x)
    refine ⟨hgz,?_,hgm,?_⟩
    · rw [he]
      exact norm_specialize _ hRp hnorm
    · rw [he,← hA]
      exact hinv


/-- A uniform analytic lifting theorem for any smoothness test and
any dimension of the variety. The open set can move with the scale. -/
theorem branches (hc : ClosedIn V (univ ×ˢ torus ι)) (h : (idealOf V).IsPrime)
    (hd : Dominates univ V) (ha : a ∈ torus ι) (hp : ∃ p ∈ V, polyAt P p ≠ 0) :
    ∃ (A : MvPolynomial ι ℂ) (d : ℕ), A ≠ 0 ∧ ∀ᶠ R : ℝ in atTop,
      ∀ U : Set (Aff ι), IsOpen U → U.Nonempty → Convex ℝ U →
        (∀ x ∈ U, ‖x‖ ≤ R ∧ eval x A ≠ 0 ∧ ‖(eval x A)⁻¹‖ ≤ R) →
        ∃ f, Branch V a P U (R ^ d) f := by
  obtain ⟨A,d,F,y,R₀,hA,hl⟩ := general_lift hc h hd ha hp
  refine ⟨A,d,hA,?_⟩
  filter_upwards [eventually_ge_atTop R₀] with R hR
  intro U ho hn hcv hU
  obtain ⟨f,hf,hl'⟩ := hl U ho hn hcv (fun x hx => (hU x hx).2.1)
  refine ⟨f,hf,?_⟩
  intro x hx
  obtain ⟨hm,hp',ht,_,hb⟩ := hl' x hx
  exact ⟨hm,hp',ht,hb R hR (hU x hx).1 (hU x hx).2.2⟩

end SEAC.Dom
