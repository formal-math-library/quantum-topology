import Canon.TangleGeneral.Generation.Proofs.Arc.Parameter
import Canon.TangleGeneral.Generation.Proofs.Arc.ToSlot

/-!
# The centres of the new families in a slot of gaps

A new family of the step to the minima or to the maxima has one horizontal point in each member,
and the member is one arc through it. In the slot of a choice of gaps that point lies in these
gaps, so the family is a centred arc there.

## Main results

* `TangleGeneral.Generation.mem_gap_of_slotAt_eq`: a point in the slot of gaps lies in them.
* `TangleGeneral.Generation.IsCentredStep.isCentredArc`: the new families of the slot are
  centred arcs.
-/

open CategoryTheory Simplicial Opposite Set HigherBord HigherTangle
open TangleGeneral.Local (Sub)

noncomputable section

namespace TangleGeneral.Generation

variable {k l : ℕ}

/-- A point between the intervals whose slot is that of gaps lies in these gaps. -/
theorem mem_gap_of_slotAt_eq {K : (Fin (k + 1) → SimplexCategory)ᵒᵖ}
    {I : ∀ i, IntSimplex (K.unop i).len l} {s : ExtSimplex l} {y : Fin (k + 1) → ℝ}
    (hy : ∀ i, IsBetween (I i) s (y i)) {c : ∀ i, Fin (K.unop i).len}
    (h : slotAt I s y = gapSlot c) (i : Fin (k + 1)) :
    y i ∈ Ioo ((I i).b (c i).castSucc s) ((I i).a (c i).succ s) := by
  have e : ∀ j, side (I i) s (y i) j = gapSide (c i) j := fun j ↦
    (Fin.castOrderIso (two_eq_len i)).injective
      (congrArg (fun f : K.unop ⟶ HigherCat.cellIndex (k + 1) (k + 1) ↦ (f i).toOrderHom j) h)
  constructor
  · have h0 : side (I i) s (y i) (c i).castSucc = 0 := (e _).trans (if_pos le_rfl)
    by_contra hb
    exact zero_ne_one (h0.symm.trans (if_neg hb))
  · have h1 : side (I i) s (y i) (c i).succ = 1 :=
      (e _).trans (if_neg (Fin.castSucc_lt_succ).not_ge)
    exact not_le.1 fun ha ↦ hy i (c i).succ ⟨ha, ((side_eq_one_iff (hy i) _).1 h1).le⟩

namespace IsCentredStep

variable {P₀ : PointCondition k} {hP₀ : IsExactCondition P₀} {W : Sub (Marked k)}
  (h : IsCentredStep hP₀ W) {K : (Fin (k + 1) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
  (c : ∀ i, Fin (K.unop i).len)

/-- **The new families of a slot of gaps whose members are single arcs are centred arcs.** -/
theorem isCentredArc (z : (newPart h.mem_of_simplicial K : SSet.{0}).obj L)
    (hz : IsArcMember P₀ z.1) (ht : (h.slot z).1 = gapSlot c) :
    IsCentredArc z.1 c (h.centre z) where
  continuous := h.continuous_centre z
  isPreconnected s := by
    have e := hz.isPreconnected s univ ordConnected_univ
      ⟨h.centre z s, h.isNewPoint_centre z s, trivial⟩
    simpa using e
  horizontal_iff x := ⟨fun hx ↦ (h.isNewPoint_iff_centre z x).1
      (hz.isNewPoint_of_isHorizontal x hx.1 hx.2),
    fun hx ↦
      let ⟨hxM, hh, _⟩ := (h.isNewPoint_iff_centre z x).2 hx
      ⟨hxM, hh⟩⟩
  mem_gap i s := mem_gap_of_slotAt_eq (fun j ↦ (h.isNewPoint_centre z s).isBetween j)
    ((h.slot_eq z (h.isNewPoint_centre z s)).symm.trans ht) i

end IsCentredStep

end TangleGeneral.Generation
