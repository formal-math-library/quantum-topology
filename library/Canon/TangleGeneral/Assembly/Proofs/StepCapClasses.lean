import Canon.TangleGeneral.Assembly.Proofs.StepCapFibre
import Canon.TangleGeneral.Assembly.Proofs.StepUniversalClasses
import Canon.TangleGeneral.Values.Proofs.BaseStep.CapMembership

/-!
# Universal configurations at a pole are the universal caps

A step chooses the configurations with a cap all of whose lifts to the parameters of the pairs
read a universal cap in the corner.  The corners of the lifts are the cap, so a configuration over
a pole with a cap is chosen exactly when its cap, as a corner of the based plane, is universal.

## Main results

* `TangleGeneral.Values.cellCorner_outerBase`: fillers of the cell are based corners.
* `TangleGeneral.Values.mem_universalAt_iff_mem_capClasses`: **the classes at a pole.**
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HomotopicalAlgebra
open SSet.modelCategoryQuillen
open CobordismLow.Local (pairCorner cornerBoundary cornerBoundary_le)
open CobordismLow.DimensionTwo.DualPart (IsAdjointable)
open Canon (mapSpace)
open TangleGeneral.DimensionOne (cappedAt classesBelow)
open TangleGeneral.RegularValues (universalOver)

noncomputable section

namespace TangleGeneral.Values

variable {j : ℕ} {X : Local.Diagram (j + 2)} {x : NUpleSimplicialSpace.Obj X}

/-- Fillers of the cell over boundaries based on the bottom and the outer sides are corners based
there. -/
theorem cellCorner_outerBase {N : SSet.{0}}
    (g : N ⟶ mapSpace (shape cornerBoundary).toDiagram (basedPlane j X x))
    (hg : g ≫ mapSpace.precomp (shapeMap (outerBase_le_left.trans
        (CobordismLow.Local.cornerLeft_le.trans CobordismLow.Local.cornerSides_le)))
          (basedPlane j X x) =
      SSet.const (constVertex (shape outerBase).toDiagram (basedPoint j X x))) :
    cellCorner g hg ≫ mapSpace.precomp (shapeMap (outerBase_le_left.trans cornerLeft_le_pairCorner))
        (basedPlane j X x) =
      SSet.const (constVertex (shape outerBase).toDiagram (basedPoint j X x)) := by
  have e : shapeMap (outerBase_le_left.trans cornerLeft_le_pairCorner) =
      shapeMap (outerBase_le_left.trans (CobordismLow.Local.cornerLeft_le.trans
        CobordismLow.Local.cornerSides_le)) ≫ shapeMap cornerBoundary_le := rfl
  rw [e, Canon.mapSpace.precomp_comp, ← Category.assoc, ← (isPullback_cellCorner g hg).w,
    Category.assoc, hg, SSet.comp_const]

/-- **The universal configurations at a pole are the universal caps.**  Let every lift of a
configuration with a cap to the parameters read, up to a path, the cap in the corner, and some lift
exist.  Then all lifts read universal caps exactly when the cap is universal in the based plane. -/
theorem mem_universalAt_iff_mem_capClasses {N : ℕ} {C : NUpleSimplicialSpace.{0} N}
    {Q L : Local.Diagram N} {T Conf Y : SSet.{0}} [SSet.KanComplex Y] {i : Q ⟶ L}
    [Fibration (mapSpace.precomp i (Canon.InjectiveReplacement.obj C))] {ρ : Y ⟶ T}
    {β : Y ⟶ mapSpace Q (Canon.InjectiveReplacement.obj C)} {label : Conf ⟶ T} (incl : Conf ⟶ Y)
    {ι : Type*} {S : ι → SSet.{0}} (f : ∀ a, S a ⟶ T)
    [∀ a, Fibration (f a)]
    (hf : Canon.IsInjectivelyFibrant X) (hS : IsNFoldSegal X)
    (hC : SatisfiesCSS X (Fin.last (j + 1)))
    (hA : ∀ e, IsAdjointable (NUpleSimplicialSpace.cells 1 (plane j X)) e)
    (corner : ∀ a, pullback (f a)
        (pullback.fst β (mapSpace.precomp i (Canon.InjectiveReplacement.obj C)) ≫ ρ) ⟶
      mapSpace (shape pairCorner).toDiagram (plane j X))
    (t : T _⦋0⦌)
    {y : (mapSpace (shape pairCorner).toDiagram (basedPlane j X x)) _⦋0⦌}
    (hy : (mapSpace.precomp (shapeMap (outerBase_le_left.trans cornerLeft_le_pairCorner))
        (basedPlane j X x)).app _ y =
      constVertex (shape outerBase).toDiagram (basedPoint j X x))
    (z : (pullback (pullback.fst label (SSet.const (X := Δ[0]) t) ≫ incl ≫ β)
      (mapSpace.precomp i (Canon.InjectiveReplacement.obj C)) : SSet.{0}) _⦋0⦌)
    (hlift : ∀ a (l : (pullback (f a) (pullback.fst β
        (mapSpace.precomp i (Canon.InjectiveReplacement.obj C)) ≫ ρ) : SSet.{0}) _⦋0⦌),
      (pullback.snd (f a) _).app (op ⦋0⦌) l =
      (cappedAt label (incl ≫ β) (mapSpace.precomp i _) t ≫
          pullback.map (incl ≫ β) (mapSpace.precomp i _) β (mapSpace.precomp i _) incl (𝟙 _) (𝟙 _)
            (by simp) (by simp)).app (op ⦋0⦌) z →
      SSet.π₀.mk ((corner a).app _ l) =
        SSet.π₀.mk ((mapSpace.postcomp _ (basedPlaneIncl j X x)).app _ y))
    (hne : ∃ a, ∃ l : (pullback (f a) (pullback.fst β
        (mapSpace.precomp i (Canon.InjectiveReplacement.obj C)) ≫ ρ) : SSet.{0}) _⦋0⦌,
      (pullback.snd (f a) _).app (op ⦋0⦌) l =
      (cappedAt label (incl ≫ β) (mapSpace.precomp i _) t ≫
          pullback.map (incl ≫ β) (mapSpace.precomp i _) β (mapSpace.precomp i _) incl (𝟙 _) (𝟙 _)
            (by simp) (by simp)).app (op ⦋0⦌) z) :
    SSet.π₀.mk z ∈ SSet.mapπ₀ (cappedAt label (incl ≫ β) (mapSpace.precomp i _) t) ⁻¹'
        universalOver incl (⋂ a, classesBelow (pullback.snd (f a) _)
          (SSet.mapπ₀ (corner a) ⁻¹' capClasses (isPlane_plane hf hS hC))) ↔
      SSet.π₀.mk y ∈ capClasses (isPlane_basedPlane j x hf hS hC) := by
  obtain ⟨a₀, l₀, h₀⟩ := hne
  rw [RegularValues.mk_mem_cappedAt_universalOver_iInter_iff incl f _ t z,
    mk_mem_capClasses_iff_of_outerBase hf hS hC hA _ hy]
  simp only [Set.mem_preimage, SSet.mapπ₀_mk]
  exact ⟨fun h ↦ hlift a₀ l₀ h₀ ▸ h a₀ l₀ h₀, fun h a l e ↦ (hlift a l e).symm ▸ h⟩

end TangleGeneral.Values

end
