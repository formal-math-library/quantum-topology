/-
The homotopy bicategory of a space of paths.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reduction.MarkedCells
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.CellBijection
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.Family
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PathPins

/-!
# The constant paths in the homotopy bicategory of a space of paths

The constant paths give a map from the homotopy bicategory of a bisimplicial Segal space to that
of its paths which reaches every object up to equivalence, every 1-morphism between constant
paths up to isomorphism and is full on 2-morphisms; both ends are retractions of it.

## Main definitions and results

* `BraidedDualizability.FramedPart.pathsMarked`, `constMarkMap`, `endMarkMap`.
* `exists_equivalence_constMarkMap`, `essSurj_constMarkMap`, `full_constMarkMap`,
  `full_endMarkMap`.
* `markMapComp_constMarkMap_endMarkMap`: both ends are retractions.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace BraidedDualizability.FramedPart

variable {Y : SimplicialObject (SimplicialObject SSet.{u})} (hr : ∀ a, IsSegalSpace (Y.obj a))
  (hc : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b))

include hr hc in
/-- The pinned space of paths is marked. -/
theorem pathsMarked : IsMarked (pinnedMark (FFT.powerSpace Δ[1] Y)) :=
  isMarked_pinned (FFT.isSegalSpace_powerSpace_row hr 1)
    (FFT.isSegalSpace_powerSpace_column hr hc 1)

/-- The constant paths, as a map of marked spaces. -/
def constMarkMap : MarkMap (isMarked_pinned hr hc) (pathsMarked hr hc) :=
  pinnedMarkMap (FFT.powerConst Δ[1] Y) hr hc (FFT.isSegalSpace_powerSpace_row hr 1)
    (FFT.isSegalSpace_powerSpace_column hr hc 1)

/-- An end, as a map of marked spaces. -/
def endMarkMap (i : Fin 2) : MarkMap (pathsMarked hr hc) (isMarked_pinned hr hc) :=
  pinnedMarkMap (pathsEv Y i) (FFT.isSegalSpace_powerSpace_row hr 1)
    (FFT.isSegalSpace_powerSpace_column hr hc 1) hr hc

/-- **Both ends of constant paths are the identity.** -/
theorem markMapComp_constMarkMap_endMarkMap (i : Fin 2) :
    FFT.markMapComp (constMarkMap hr hc) (endMarkMap hr hc i) =
      FFT.markMapId (isMarked_pinned hr hc) := by
  refine FFT.FamilyObj.markMap_ext ?_ (funext fun x => ?_)
  · exact (Bridge.pinnedMap_comp _ _).trans
      ((congrArg pinnedMap (powerConst_pathsEv i)).trans (Bridge.pinnedMap_id _))
  · exact congrArg (fun φ : Y ⟶ Y => mapPoint φ x) (powerConst_pathsEv i)

include hr in
/-- Constant paths are a weak equivalence in every level. -/
theorem isWeakEquivalence_powerConst_app (a b : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence (((FFT.powerConst Δ[1] Y).app a).app b) :=
  have := (hr a).kanComplex_obj b
  FFT.isWeakEquivalence_constFamily 1 ((Y.obj a).obj b)

/-- **Every object is equivalent to a constant path.** -/
theorem exists_equivalence_constMarkMap (x : MarkedBicat (pathsMarked hr hc)) :
    ∃ x₀ : MarkedBicat (isMarked_pinned hr hc),
      Nonempty (Bicategory.Equivalence x ((constMarkMap hr hc).pseudofunctor.obj x₀)) := by
  have hW := FFT.isSegalSpace_powerSpace_row hr 1 (Y := Y)
  have := (hW (op ⦋0⦌)).kanComplex_obj (op ⦋0⦌)
  obtain ⟨c, hc'⟩ :=
    (isWeakEquivalence_powerConst_app hr (op ⦋0⦌) (op ⦋0⦌)).bijective_mapπ₀.2 (SSet.π₀.mk x.mark)
  obtain ⟨m, rfl⟩ := c.mk_surjective
  rw [SSet.mapπ₀_mk] at hc'
  obtain ⟨p, hp, mp⟩ := exists_pin_of_π₀_eq hc'.symm
  obtain ⟨f, g, ⟨η⟩, ⟨ε⟩, -, -⟩ := exists_equivalence_of_pins (hrows := hW)
    (hcols := FFT.isSegalSpace_powerSpace_column hr hc 1)
    (a := x) (a' := (constMarkMap hr hc).pseudofunctor.obj ⟨m⟩)
    ((mapPoint_pinnedι_pinPoint x.mark).trans hp.symm) (markOf_pinPoint x.mark) mp
  exact ⟨⟨m⟩, ⟨Bicategory.Equivalence.mkOfAdjointifyCounit η ε⟩⟩

/-- **Every 1-morphism between constant paths is one, up to isomorphism.** -/
theorem essSurj_constMarkMap (a b : MarkedBicat (isMarked_pinned hr hc)) :
    ((constMarkMap hr hc).pseudofunctor.mapFunctor a b).EssSurj := by
  refine ⟨fun f => ?_⟩
  obtain ⟨ω, hω, e⟩ := exists_pinnedPoint_lift (FFT.isSegalSpace_powerSpace_row hr 1) hr
    (isWeakEquivalence_powerConst_app hr) f.edge ![a.mark, b.mark] fun v => by
      rw [marksOf_edge (FFT.isSegalSpace_powerSpace_row hr 1)
        (FFT.isSegalSpace_powerSpace_column hr hc 1) f]
      fin_cases v <;> rfl
  let f₀ : MarkedArr (isMarked_pinned hr hc) a b :=
    ⟨ω, (marksOf_levelMap (SimplexCategory.δ (1 : Fin 2)) ω 0).trans (congrFun hω 0),
      (marksOf_levelMap (SimplexCategory.δ (0 : Fin 2)) ω 0).trans (congrFun hω 1)⟩
  obtain ⟨i⟩ := HoPoint.nonempty_iso_of_π₀_eq (hZ := (pathsMarked hr hc).isPinned.segal 1)
    (p := ((constMarkMap hr hc).arr f₀).point) (q := ⟨f.edge⟩) e
  exact ⟨f₀, ⟨isoOfCell i⟩⟩

/-- **Constant paths are full on 2-morphisms.** -/
theorem full_constMarkMap (a b : MarkedBicat (isMarked_pinned hr hc)) :
    ((constMarkMap hr hc).pseudofunctor.mapFunctor a b).Full where
  map_surjective {f g} α :=
    (bijective_cell_pinnedMarkMap (FFT.powerConst Δ[1] Y)
      (FFT.isSegalSpace_powerSpace_row hr 1) (FFT.isSegalSpace_powerSpace_column hr hc 1)
      (fun b => isWeakEquivalence_powerConst_app hr _ b)
      (fun b => isWeakEquivalence_powerConst_app hr _ b) f g).2 α

include hr in
/-- The ends are a weak equivalence in every level. -/
theorem isWeakEquivalence_pathsEv_app (i : Fin 2) (a b : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence (((pathsEv Y i).app a).app b) :=
  IsWeakEquivalence.of_comp_left (isWeakEquivalence_powerConst_app hr a b)
    (by
      rw [← NatTrans.comp_app, ← NatTrans.comp_app, powerConst_pathsEv]
      exact isWeakEquivalence_id _)

/-- **The ends are full on 2-morphisms.** -/
theorem full_endMarkMap (i : Fin 2) (a b : MarkedBicat (pathsMarked hr hc)) :
    ((endMarkMap hr hc i).pseudofunctor.mapFunctor a b).Full where
  map_surjective {f g} α :=
    (bijective_cell_pinnedMarkMap (pathsEv Y i) hr hc
      (fun b => isWeakEquivalence_pathsEv_app hr i _ b)
      (fun b => isWeakEquivalence_pathsEv_app hr i _ b) f g).2 α

end BraidedDualizability.FramedPart

end
