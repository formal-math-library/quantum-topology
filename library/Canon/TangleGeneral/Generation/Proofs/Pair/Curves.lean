import Canon.TangleGeneral.Generation.Proofs.Pair.FormPoints
import Canon.TangleGeneral.Generation.Proofs.Pair.FormSlot

/-!
# The curves with extrema or the form of a pair

The horizontal points of a form of a pair lie over the cell in the gap, so they have the slot of
the centre.  In selected intervals which keep one of them the family keeps the form, hence the
families which have only extrema or the form of a pair are a subdiagram of the marked curves.

## Main definitions

* `TangleGeneral.Generation.pairCurves`: the families with only extrema or with the form of a pair.

## Main results

* `TangleGeneral.Generation.mem_pairPart_map_of_isHorizontal`: selected intervals with a horizontal
  point keep the form.
* `TangleGeneral.Generation.pairCurves_le_framedCurves`: these families have framed heights.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set HigherBord HigherTangle
open TangleGeneral.Local (Sub)

noncomputable section

namespace TangleGeneral.Generation

variable {k : ℕ}

/-- A horizontal point of a form lies over the cell and in the gap. -/
theorem PairArc.IsFormOf.horizontal_mem_gap {l : ℕ} {kk : Fin (k + 1) → ℕ} {A : PairArc k l}
    {σ : MarkedSimplex kk l} {c : ∀ i, Fin (kk i)} (hA : A.IsFormOf σ c)
    {x : Total 0 (k + 1) l} (hx : x ∈ σ.M) (hh : IsHorizontal σ.M x) (i : Fin (k + 1)) :
    x.2.1 i ∈ Ioo ((σ.I i).b (c i).castSucc x.2.2) ((σ.I i).a (c i).succ x.2.2) := by
  obtain ⟨hbox, v, hv, hxv⟩ := (hA.carrier x).1 hx
  rw [← hxv]
  induction i using Fin.lastCases with
  | cast i => exact hA.cell x.2.2 v hv i
  | last =>
    have hvb : v ∈ A.boxTimes σ x.2.2 :=
      ⟨hv, show (A.path (v, x.2.2.1), x.2.2) ∈ _ by rw [hxv]; exact hbox⟩
    obtain ⟨hγ, -⟩ := hA.isCurveAt hvb hxv
    have hd := hh.deriv_height hγ
    rw [deriv_comp_const_add (fun u ↦ A.path (u, x.2.2.1) (Fin.last k)), add_zero] at hd
    have hp := hA.profile x.2.2
    have hT := A.isOpen_times x.2.2
    have hc := A.ordConnected x.2.2
    exact ⟨not_le.1 fun h ↦ (hp.deriv_pos_of_le hT hc (A.zero_mem _) hv h).ne' hd,
      not_le.1 fun h ↦ (hp.deriv_pos_of_ge hT hc (A.zero_mem _) hv h).ne' hd⟩

variable {K K' : (Fin (k + 1) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ} {J : Set ℝ}

/-- **Selected intervals with a horizontal point keep the form.** -/
theorem mem_pairPart_map_of_isHorizontal (g : K ⟶ K') (z : (pairPart J K : SSet.{0}).obj L)
    {x : Total 0 (k + 1) L.unop.len}
    (hx : x ∈ (MarkedSimplex.toTangSimplex (((Marked k).map g).app L z.1)).M)
    (hh : IsHorizontal (MarkedSimplex.toTangSimplex (((Marked k).map g).app L z.1)).M x) :
    ((Marked k).map g).app L z.1 ∈ (pairPart J K').obj L := by
  obtain ⟨c, A, hA, -⟩ := z.2
  have hgap := hA.horizontal_mem_gap hx.1 ((isHorizontal_inter_iff _ hx.2).1 hh)
  have hslot : slotAt (MarkedSimplex.toTangSimplex z.1).I x.2.2 (A.path (0, x.2.2.1)) =
      slotAt (MarkedSimplex.toTangSimplex z.1).I x.2.2 x.2.1 := funext fun i ↦ congrArg
    (fun f : _ →o Fin 2 ↦ SimplexCategory.Hom.mk ((Fin.castOrderIso (two_eq_len i) :
      Fin 2 →o Fin ((HigherCat.cellIndex (k + 1) (k + 1) i).len + 1)).comp f))
    (side_eq_of_mem_gap (hA.centre_mem_gap x.2.2 i) (hgap i))
  rw [mem_pairPart_map_iff, pairSlot_eq z hA x.2.2, hslot]
  exact (mem_boxFamily_reindex_iff (fun i ↦ isBetween_of_mem_gap (hgap i)) g).1 hx.2

/-- **The marked curves with only extrema or with the form of a pair.** -/
def pairCurves (k : ℕ) : Sub (Marked k) :=
  Sub.ofMem (fun {K L} z ↦ (maximaCurves k).Mem z ∨ z ∈ (pairPart univ K).obj L)
    (fun f _ h ↦ h.imp ((maximaCurves k).mem_map f) fun h ↦ (pairPart univ _).map f h)
    fun g L z h ↦ by
      refine h.elim (fun h ↦ Or.inl ((maximaCurves k).mem_app g h)) fun h ↦ ?_
      refine or_iff_not_imp_right.2 fun hg x hx hh ↦ ?_
      exact absurd (mem_pairPart_map_of_isHorizontal g ⟨z, h⟩ hx hh) hg

/-- The curves with only extrema are among them. -/
theorem maximaCurves_le_pairCurves (k : ℕ) : maximaCurves k ≤ pairCurves k :=
  fun _ _ _ h ↦ Or.inl h

/-- **They have framed heights.** -/
theorem pairCurves_le_framedCurves (k : ℕ) : pairCurves k ≤ framedCurves k := by
  rintro K L z (h | ⟨c, A, hA, -⟩)
  · exact maximaCurves_le_framedCurves k z h
  · exact hA.hasPoints_framedPoint

/-- They are the union of the extrema and the forms. -/
theorem pairPart_sup_maximaCurves (K : (Fin (k + 1) → SimplexCategory)ᵒᵖ) :
    pairPart univ K ⊔ (maximaCurves k).set K = (pairCurves k).set K :=
  Subfunctor.ext (funext fun _ ↦ Set.ext fun _ ↦ or_comm)

end TangleGeneral.Generation
