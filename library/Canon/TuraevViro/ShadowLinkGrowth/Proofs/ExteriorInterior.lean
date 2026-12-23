/-
The interior of the exterior of a fundamental shadow link is the complement of the link.
-/
import Canon.Lemmas.Topology.FundamentalShadowLink.BlowUp
import Canon.TuraevViro.ShadowLinkGrowth.Proofs.ExteriorModel

/-!
# The interior of the exterior

A truncated octahedron without its cuts is the piece of the link complement, compatibly with the
gluings of the cells and of the pieces, so the model of the exterior without the cuts is the
complement of the link.

## Main results

* `FundamentalShadowLink.interiorHomeomorph`: `D.cellBoundaryᶜ ≃ₜ D.linkᶜ`.
* `FundamentalShadowLink.connectedSpace_linkCompl`: the complement is connected.
-/

noncomputable section

open Set Topology

namespace FundamentalShadowLink

/-- A truncated octahedron without its cuts as a part of the cell. -/
def openCell (q : ↥(octBelow (5 / 6))) : OctCell :=
  ⟨q.1, ⟨q.2.1.1, fun i j h => (q.2.2 i j h).le⟩, q.2.1.2⟩

/-- The part without the cuts is open in the cell. -/
theorem isOpenEmbedding_openCell : IsOpenEmbedding openCell := by
  have hc : Continuous openCell := continuous_subtype_val.subtype_mk _
  refine ⟨IsEmbedding.of_comp hc continuous_subtype_val IsEmbedding.subtypeVal, ?_⟩
  have : range openCell = ⋂ i, ⋂ j, ⋂ _ : i ≠ j, {q : OctCell | q.1 i + q.1 j < 5 / 6} := by
    ext q
    simp only [mem_iInter, mem_range, mem_ofPred_eq]
    exact ⟨fun ⟨r, hr⟩ i j h => hr ▸ r.2.2 i j h,
      fun h => ⟨⟨q.1, ⟨q.2.1.1, q.2.2⟩, h⟩, rfl⟩⟩
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ =>
      isOpen_lt ((OctCell.continuous_coord i).add (OctCell.continuous_coord j)) continuous_const

/-- Equal points of the open cell. -/
theorem openCell_injective : Function.Injective openCell :=
  isOpenEmbedding_openCell.injective

variable {g : ℕ} (D : FundamentalShadowLink g)

/-- A point of a cell off the cuts, in the model of the exterior. -/
def openCellMk (x : Fin g × ↥(octBelow (5 / 6)) × Bool) : ↥(D.cellBoundaryᶜ) :=
  ⟨D.cellMk (x.1, openCell x.2.1, x.2.2), fun h => by
    obtain ⟨i, j, hij, e⟩ := D.cellMk_mem_cellBoundary_iff.1 h
    exact (x.2.1.2.2 i j hij).ne e⟩

/-- The point of the complement of a point of a cell off the cuts. -/
def openCellPiece (x : Fin g × ↥(octBelow (5 / 6)) × Bool) : D.Complement :=
  D.pieceMap x.1 x.2.2 (pieceHomeomorph x.2.1)

/-- The cells off the cuts cover the interior of the model. -/
theorem openCellMk_surjective : Function.Surjective D.openCellMk := by
  rintro ⟨m, hm⟩
  obtain ⟨⟨v, q, b⟩, rfl⟩ := Quot.exists_rep (r := D.CellGlued) m
  refine ⟨(v, ⟨q.1, ⟨q.2.1.1, q.2.2⟩, fun i j h => ?_⟩, b), rfl⟩
  exact lt_of_le_of_ne (q.2.1.2 i j h) fun e =>
    hm (D.cellMk_mem_cellBoundary_iff.2 ⟨i, j, h, e⟩)

/-- The pieces cover the complement. -/
theorem openCellPiece_surjective : Function.Surjective D.openCellPiece := by
  intro y
  obtain ⟨v, b, q, rfl⟩ := D.exists_pieceMap_eq y
  exact ⟨(v, pieceHomeomorph.symm q, b), by simp [openCellPiece]⟩

/-- Cells and pieces have the same identifications. -/
theorem openCellMk_eq_iff {x y : Fin g × ↥(octBelow (5 / 6)) × Bool} :
    D.openCellMk x = D.openCellMk y ↔ D.openCellPiece x = D.openCellPiece y := by
  obtain ⟨v, q, b⟩ := x
  obtain ⟨w, r, c⟩ := y
  have hhex : ∀ q : ↥(octBelow (5 / 6)),
      (∃ k, q.1 k = 0) ↔ ∃ j, pieceHomeomorph q ∈ hexagon j := fun q =>
    exists_congr fun k => (pieceHomeomorph_apply_eq_zero_iff q k).symm
  rw [openCellPiece, openCellPiece, D.pieceMap_eq_iff]
  refine Iff.trans Subtype.ext_iff (Iff.trans D.mk_cell_eq_iff (or_congr ?_ (exists_congr fun i => ?_)))
  · exact and_congr Iff.rfl (and_congr
      (openCell_injective.eq_iff.trans pieceHomeomorph.injective.eq_iff.symm)
      (or_congr Iff.rfl (hhex q)))
  · refine and_congr (pieceHomeomorph_apply_eq_two_thirds_iff q i).symm
      (and_congr Iff.rfl (and_congr ?_ (or_congr Iff.rfl ?_)))
    · let q' : ↥(octBelow (5 / 6)) := ⟨fun m => q.1 ((D.gluing (v, i)).symm m),
        ⟨fun _ => q.2.1.1 _, (Equiv.sum_comp (D.gluing (v, i)).symm q.1).trans q.2.1.2⟩,
        fun _ _ h => q.2.2 _ _ ((D.gluing (v, i)).symm.injective.ne h)⟩
      show openCell q' = openCell r ↔ _
      rw [openCell_injective.eq_iff, ← pieceHomeomorph_perm (D.gluing (v, i)) (q' := q')
        fun _ => rfl, pieceHomeomorph.injective.eq_iff]
    · rw [← hhex q]
      show (∃ k, q.1 ((D.gluing (v, i)).symm k) = 0) ↔ _
      exact ⟨fun ⟨k, hk⟩ => ⟨_, hk⟩, fun ⟨k, hk⟩ => ⟨D.gluing (v, i) k, by simpa using hk⟩⟩

/-- The cells off the cuts give the topology of the interior of the model. -/
theorem isQuotientMap_openCellMk : IsQuotientMap D.openCellMk := by
  have hemb : IsOpenEmbedding fun x : Fin g × ↥(octBelow (5 / 6)) × Bool =>
      (x.1, openCell x.2.1, x.2.2) :=
    IsOpenEmbedding.id.prodMap (isOpenEmbedding_openCell.prodMap IsOpenEmbedding.id)
  have hc : Continuous D.openCellMk := (D.continuous_cellMk.comp hemb.continuous).subtype_mk _
  refine (isQuotientMap_iff _).2
    ⟨.of_isOpen_preimage_iff_isOpen fun U => ⟨fun h => ?_, fun h => h.preimage hc⟩,
      D.openCellMk_surjective⟩
  have hO : IsOpen (Subtype.val '' U) := by
    refine D.isQuotientMap_cellMk.isOpen_preimage.1 ?_
    convert hemb.isOpenMap _ h using 1
    ext ⟨v, q, b⟩
    constructor
    · rintro ⟨u, hu, hv⟩
      have hlt : ∀ i j, i ≠ j → q.1 i + q.1 j < 5 / 6 := fun i j hij =>
        lt_of_le_of_ne (q.2.1.2 i j hij) fun e =>
          u.2 (hv ▸ D.cellMk_mem_cellBoundary_iff.2 ⟨i, j, hij, e⟩)
      let x : Fin g × ↥(octBelow (5 / 6)) × Bool := (v, ⟨q.1, ⟨q.2.1.1, q.2.2⟩, hlt⟩, b)
      have hux : u = D.openCellMk x := Subtype.ext hv
      exact ⟨x, mem_preimage.2 (hux ▸ hu), rfl⟩
    · rintro ⟨x, hx, e⟩
      exact ⟨D.openCellMk x, hx, congrArg D.cellMk e⟩
  exact (Subtype.val_injective.preimage_image U) ▸ hO.preimage continuous_subtype_val

/-- The pieces give the topology of the complement, through the cells. -/
theorem isQuotientMap_openCellPiece : IsQuotientMap D.openCellPiece := by
  have hc : Continuous D.openCellPiece := by
    refine continuous_prod_of_discrete_left.2 fun v => ?_
    refine continuous_prod_of_discrete_right.2 fun b => ?_
    exact (D.pieceMap v b).continuous.comp pieceHomeomorph.continuous
  refine (isQuotientMap_iff _).2
    ⟨.of_isOpen_preimage_iff_isOpen fun U => ⟨fun h => ?_, fun h => h.preimage hc⟩,
      D.openCellPiece_surjective⟩
  refine D.isOpen_iff_pieceMap.2 fun v b => ?_
  rw [← pieceHomeomorph.isOpen_preimage]
  exact h.preimage
    ((continuous_const (y := v)).prodMk (continuous_id.prodMk (continuous_const (y := b))))

/-- **The interior of the model of the exterior is the complement of the link.** -/
def interiorHomeomorph : ↥(D.cellBoundaryᶜ) ≃ₜ ↥D.linkᶜ :=
  let f := Function.surjInv D.openCellMk_surjective
  let h := Function.surjInv D.openCellPiece_surjective
  have hf : ∀ x, D.openCellPiece (f (D.openCellMk x)) = D.openCellPiece x := fun _ =>
    D.openCellMk_eq_iff.1 (Function.surjInv_eq D.openCellMk_surjective _)
  have hh : ∀ x, D.openCellMk (h (D.openCellPiece x)) = D.openCellMk x := fun _ =>
    D.openCellMk_eq_iff.2 (Function.surjInv_eq D.openCellPiece_surjective _)
  { toFun := fun m => D.openCellPiece (f m)
    invFun := fun y => D.openCellMk (h y)
    left_inv := fun m => (hh (f m)).trans (Function.surjInv_eq D.openCellMk_surjective m)
    right_inv := fun y => (hf (h y)).trans (Function.surjInv_eq D.openCellPiece_surjective y)
    continuous_toFun := D.isQuotientMap_openCellMk.continuous_iff.2 <|
      D.isQuotientMap_openCellPiece.continuous.congr fun x => (hf x).symm
    continuous_invFun := D.isQuotientMap_openCellPiece.continuous_iff.2 <|
      D.isQuotientMap_openCellMk.continuous.congr fun x => (hh x).symm }

/-- The complement of the link is connected. -/
theorem connectedSpace_linkCompl : ConnectedSpace ↥D.linkᶜ :=
  inferInstanceAs (ConnectedSpace D.Complement)

end FundamentalShadowLink

end
