import SEAC.AxUltraEval
import SEAC.AxFrame

/-!
# A finite pivot pattern lifts to a frame of rows and derivations
-/

noncomputable section
namespace SEAC.Ax
open Set Filter EAC21.Arc
open scoped Classical

variable {I ι : Type} [Fintype ι] {K : Flag.Base} [IsAlgClosed K] {u : Ultrafilter I}
  {z y : I → ι → ℂ} {s : Finset ι} {t : Finset (ι ⊕ ι)}

theorem lift_frame (h : ∀ᶠ a in (u : Filter I), Frame K s t (z a) (y a))
    (hy : ∀ a i, y a i ≠ 0) (model : Model K (vec u z) (vec u y))
    (hn : ∀ a, ¬ ∀ i, y a i ∈ K) :
    deg K (range (vec u z) ∪ range (vec u y)) =
      deg (Up u K) (range (vec u z) ∪ range (vec u y)) ∧
    ∃ m : I → ι → ℤ, ∀ᶠ a in (u : Filter I),
      m a ≠ 0 ∧ Flag.rowAdd (z a) (m a) ∈ K := by
  choose m hm using fun j : ↥(sᶜ) => event_choice (h.mono fun _ ha => ha.2.2.1 j)
  choose d hd using fun j : t => event_choice (h.mono fun _ ha => ha.2.2.2 j)
  obtain ⟨a,ha⟩ := h.exists
  have hlt := ha.1
  have hle := ha.2.1
  constructor
  · let M (j : ↥(sᶜ)) := coeff u K (m j)
    have hi : LinearIndependent (Up u K) M :=
      pivot_over (⟨Subtype.val,Subtype.val_injective⟩ : ↥(sᶜ) ↪ ι) M
        (fun j => coeff_ne ((hm j).mono fun _ he => he.1))
        (fun j k e => coeff_zero ((hm j).mono fun _ he => he.2.1 k e))
    let x (i : t) := vec u (fun a => Sum.elim (z a) (y a)) i.val
    refine compare_degrees (liftD_constants u K) model.unit model.total model.strict M hi
      (fun j => addMap_zero ((hm j).mono fun _ he => he.2.2.1))
      (fun b j => logMap_zero hy ((hm j).mono fun _ he => he.2.2.2) b)
      d x ?_ ?_ ?_ (vec_nonconstant u hn)
    · intro i
      unfold x
      rw [vec_sum]
      cases i.val with
      | inl j => exact .inl (mem_range_self j)
      | inr j => exact .inr (mem_range_self j)
    · intro j i
      unfold x vec
      rw [liftD_pack]
      by_cases e : i = j
      · rw [ite_eq_left e]
        exact pack_eq (g := fun _ => (1 : ℂ)) |>.mpr ((hd j).mono fun _ he => by
          simpa [e] using he i)
      · rw [ite_eq_right e,pack_zero]
        exact (hd j).mono fun _ he => by simpa [e] using he i
    · rw [Fintype.card_coe,Fintype.card_coe,Finset.card_compl]
      omega
  · obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < (sᶜ).card by rw [Finset.card_compl]; omega)
    let j : ↥(sᶜ) := ⟨i,hi⟩
    exact ⟨m j,(hm j).mono fun _ he => ⟨fun e => he.1 (congrFun e _),he.2.2.1⟩⟩

end SEAC.Ax
