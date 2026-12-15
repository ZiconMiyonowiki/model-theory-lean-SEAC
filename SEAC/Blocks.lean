import SEAC.Cases

/-!
# Independent assembly of the low and dominant cases

Each of the two routes uses only its own class of strict blocks.
-/

noncomputable section
namespace SEAC
open EAC21 Geo Cardinal
open scoped ENat

variable {n : ℕ} {V : Set (Ambient (Fin n))} {p : Ambient (Fin n)} {K : Geo.Base ℂ}
  {a : Aff (Fin n)} {P₀ : Submodule ℚ ℂ → Prop}

theorem Sliced.solve {eligible : Cardinal → Prop}
    (h : Sliced V K p) (hv : EACOMA.Admissible V)
    (ext : Flag.RelativeExtensions P₀) (hK : Flag.FiniteBase K) (ha : a ∈ torus _)
    (hka : Set.range a ⊆ K) (hp : eligible (Flag.adim K p.1))
    (solve : ∀ (L : Flag.Base) (A : Submodule ℚ ℂ) (x y : Aff (Fin n)),
      Flag.RelativeSC L A → Flag.FiniteBase L → (∀ i, y i ≠ 0) →
      Flag.Free L x y → Flag.Rotund L x y → Flag.dim L x y ⊤ = Fintype.card (Fin n) →
      eligible (Flag.adim L x) → Flag.Solved L x y) :
    OrbitSolution K p a := by
  obtain ⟨L,A,hKL,hL,sc,_⟩ := ext K hK
  obtain ⟨σ,hσ,hf,he,hd⟩ := Flag.move_rows hKL hL h.free
  have hy (i : Fin n) : (σ ∘ p.2) i ≠ 0 :=
    (map_ne_zero_iff σ σ.injective).mpr (h.nonzero hv i)
  have hm (i : Fin n) : a i ∈ L := hKL (hka ⟨i,rfl⟩)
  have ht := h.full
  rw [Flag.qDim,Flag.integral_top] at ht
  have hr := (Flag.qRotund_iff.mp (h.rotund hv)).congr he
  have hs := solve L A _ ((σ ∘ p.2) / a) sc hL
    (fun i => div_ne_zero (hy i) (ha i)) (hf.div ha hm) (hr.div ha hm)
    (by rw [Flag.dim_div _ _ ha hm,he,ht]) (by rw [hd]; exact hp)
  obtain ⟨τ,hτ,hsol⟩ := Flag.translated_of_solved ha hm hs
  exact ⟨σ.trans τ,hσ.comp (hτ.small hKL),hsol⟩

theorem strong_of_low (ext : Flag.RelativeExtensions P₀)
    (solve : Flag.RelativePointInput P₀ (fun _ p => p ≤ 2))
    (hn : 0 < n) (hv : EACOMA.Admissible V) (ha : a ∈ torus _)
    (hp : additiveDimension V ≤ 2) : Strong V a := by
  apply strong_of_sliced hn hv
  intro K hK hka q h
  apply h.solve (eligible := fun p => p ≤ 2) hv ext hK ha hka (h.low hp)
  exact fun _ _ _ _ => Flag.reduce_low (solve.strict ext)

theorem strong_of_dominant (ext : Flag.RelativeExtensions P₀)
    (solve : Flag.RelativePointInput P₀ (fun n p => p = n))
    (hn : 0 < n) (hv : EACOMA.Admissible V) (ha : a ∈ torus _)
    (hp : additiveDimension V = n) : Strong V a := by
  apply strong_of_sliced hn hv
  intro K hK hka q h
  apply h.solve (eligible := fun p => p = Fintype.card (Fin n)) hv ext hK ha hka (h.dominant hp)
  exact fun _ _ _ _ => Flag.reduce_full (solve.strict ext)

end SEAC
