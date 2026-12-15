import SEAC.DomAlgebra
import Mathlib.Tactic.Abel

/-!
# Transversality from the normal derivative along a contained graph
-/
noncomputable section
namespace SEAC.Dom
open Filter Topology Set EAC21 MvPolynomial
open scoped Classical BigOperators
variable {ι σ : Type} [Fintype ι] [Fintype σ]

variable {V : Set (Ambient ι)} {f g : Aff ι → Aff ι} {z : Aff ι}

theorem graph_fderiv (hf : DifferentiableAt ℂ f z) (u : Aff ι) :
    fderiv ℂ (graph f) z u = (u,fderiv ℂ f z u) := by
  change fderiv ℂ (fun x => (id x,f x)) z u = _
  rw [differentiableAt_id.fderiv_prodMk hf,fderiv_id]
  rfl

theorem regular_univ (z : Aff ι) :
    RegularAt univ z (fun _ => (0 : Aff Empty)) := by
  refine ⟨mem_univ z,analyticAt_const,Eventually.of_forall (fun _ => iff_of_true
    (mem_univ _) rfl),fun _ => ⟨0,Subsingleton.elim _ _⟩⟩

theorem transverse_of_graph (hg : AnalyticAt ℂ g z) (hf : AnalyticAt ℂ f z)
    (hm : SmoothPoint V (graph g z)) (he : f z = g z)
    (hv : ∀ᶠ x in 𝓝 z, graph f x ∈ V)
    (hd : Function.Surjective (fderiv ℂ g z - fderiv ℂ f z)) :
    RelativeTransverse univ V g z := by
  obtain ⟨Z,nZ,sZ,dZ,A,hA⟩ := hm
  have hgraph : graph f z = graph g z := Prod.ext rfl he
  obtain ⟨hmem,ha,hzero,hs⟩ := hA
  have hfa : AnalyticAt ℂ A (graph f z) := hgraph.symm ▸ ha
  have hk : ∀ u, fderiv ℂ A (graph g z) (u,fderiv ℂ f z u) = 0 := by
    have hz : ∀ᶠ w in 𝓝 (graph f z), w ∈ V ↔ A w = 0 := by rw [hgraph]; exact hzero
    have hfg := analyticAt_graph hf
    have heq : A ∘ graph f =ᶠ[𝓝 z] (fun _ => (0 : Z)) := by
      filter_upwards [hv,hfg.continuousAt.eventually hz] with x hx hx' using hx'.mp hx
    have hh := heq.fderiv_eq (𝕜 := ℂ)
    rw [fderiv_comp _ hfa.differentiableAt hfg.differentiableAt,hgraph,fderiv_const_apply] at hh
    intro u
    rw [← graph_fderiv hf.differentiableAt]
    exact DFunLike.congr_fun hh u
  refine relative_of_equations (regular_univ z) hg hmem ha hzero ?_ ?_
  · intro v _
    exact show fderiv ℂ (fun _ => (0 : Aff Empty)) z v.1 = 0 from Subsingleton.elim _ _
  · rw [fderiv_comp _ ha.differentiableAt (analyticAt_graph hg).differentiableAt]
    intro b
    obtain ⟨⟨x,y⟩,hxy⟩ := hs b
    obtain ⟨u,hu⟩ := hd (y - fderiv ℂ f z x)
    change fderiv ℂ g z u - fderiv ℂ f z u = _ at hu
    have heq : (x,y) = (x-u,fderiv ℂ f z (x-u)) + (u,fderiv ℂ g z u) := by
      apply Prod.ext
      · exact (sub_add_cancel _ _).symm
      · change y = fderiv ℂ f z (x-u) + fderiv ℂ g z u
        rw [map_sub]
        calc y = (y - fderiv ℂ f z x) + fderiv ℂ f z x := (sub_add_cancel _ _).symm
             _ = _ := by rw [← hu]; abel
    rw [heq,map_add,hk,zero_add] at hxy
    refine ⟨u,?_⟩
    rw [ContinuousLinearMap.comp_apply,graph_fderiv hg.differentiableAt]
    exact hxy

theorem exp_fderiv (a z v : Aff ι) (i : ι) :
    fderiv ℂ (expMap a) z v i = a i * (Complex.exp (z i) * v i) := by
  have h := fderiv_apply (analyticAt_expMap a z).differentiableAt i
  have hd := (((ContinuousLinearMap.proj i : Aff ι →L[ℂ] ℂ).hasFDerivAt (x := z)).cexp.const_mul
    (a i)).fderiv
  exact DFunLike.congr_fun (h.symm.trans hd) v

theorem exp_injective {a : Aff ι} (ha : a ∈ torus ι) (z : Aff ι) :
    Function.Injective (fderiv ℂ (expMap a) z) := by
  intro u v hu
  funext i
  have hv := congrFun hu i
  rw [exp_fderiv,exp_fderiv] at hv
  exact mul_left_cancel₀ (Complex.exp_ne_zero _) (mul_left_cancel₀ (ha i) hv)

/-- The derivative of a strict contraction has no nonzero fixed vector.
At a fixed point of `F`, the graph of `g ∘ F` inside `V` therefore
certifies transversality of the graph of the local immersion `g`. -/
theorem transverse_of_fixed {F : Aff ι → Aff ι} (hF : AnalyticAt ℂ F z)
    (hg : AnalyticAt ℂ g z) (hi : Function.Injective (fderiv ℂ g z))
    (hm : SmoothPoint V (graph g z)) (he : F z = z)
    (hv : ∀ᶠ x in 𝓝 z, graph (g ∘ F) x ∈ V) (hd : ‖fderiv ℂ F z‖ < 1) :
    RelativeTransverse univ V g z := by
  have hga : AnalyticAt ℂ g (F z) := by rw [he]; exact hg
  refine transverse_of_graph hg (hga.comp hF) hm (congrArg g he) hv ?_
  rw [fderiv_comp _ hga.differentiableAt hF.differentiableAt,he]
  let B := fderiv ℂ g z - (fderiv ℂ g z).comp (fderiv ℂ F z)
  apply (LinearMap.injective_iff_surjective (f := B.toLinearMap)).mp
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  change fderiv ℂ g z u - fderiv ℂ g z (fderiv ℂ F z u) = 0 at hu
  have heq := hi (sub_eq_zero.mp hu)
  by_contra hn
  have hlt := ((fderiv ℂ F z).le_opNorm u).trans_lt
    ((mul_lt_mul_of_pos_right hd (norm_pos_iff.mpr hn)).trans_eq (one_mul _))
  exact (ne_of_lt hlt) (congrArg norm heq.symm)

end SEAC.Dom
