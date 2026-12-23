import Canon.TangleGeneral.Values.Proofs.BirthPath.Aligned
import Canon.TangleGeneral.Values.Proofs.Exports.Boxes

/-!
# Pairs of fillers over old data with a unit

Over old data with a unit the maps out of the configuration are the fillers of the upper left box
and also those of the long box.  So when, over a configuration whose boundary is that of the upper
left box, the boundary of a cell of paths is read up to homotopy as the long box at the near end
and given values at the far one, the pairs of fillers over it form a contractible space.

## Main definitions

* `TangleGeneral.Values.withFarEnd`: fillers of the near end with given values at the far one.
* `TangleGeneral.Values.fillersMap`: fillers along isomorphic cells.
* `TangleGeneral.Values.regionUpperLeft`, `regionLong`: configurations over old data, in the two
  boxes.

## Main results

* `TangleGeneral.Values.isWeakEquivalence_toUnit_pairs_fibre_of_unit`: **the fibre of the pairs
  over old data with a unit is contractible**.
-/

open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra HigherCat
open CartesianMonoidalCategory (toUnit)
open SSet.modelCategoryQuillen
open CobordismLow.Local (hullBoundary upperLeftVertices longVertices)
open CobordismGeneral.Generation (cubeBox cubeIndex cubeOld cubeOld_le cubeCell_le cubeOld_le_long
  cubeLong_le)
open Canon (mapSpace IsInjectivelyFibrant)

noncomputable section

namespace TangleGeneral.Values

variable {J : Type} [SmallCategory J] {Z : J ⥤ SSet.{0}}

section Fillers

variable {A B A' B' : J ⥤ SSet.{0}} {i : A ⟶ B} {i' : A' ⟶ B'} {eA : A ⟶ A'} {eB : B ⟶ B'}

/-- The fillers of a cell, along a map from another one. -/
abbrev fillersMap (w : eA ≫ i' = i ≫ eB) {x : (mapSpace A' Z) _⦋0⦌} {y : (mapSpace A Z) _⦋0⦌}
    (h : (mapSpace.precomp eA Z).app _ x = y) :
    pullback (mapSpace.precomp i' Z) (SSet.const (X := Δ[0]) x) ⟶
      pullback (mapSpace.precomp i Z) (SSet.const (X := Δ[0]) y) :=
  pullback.map _ _ _ _ (mapSpace.precomp eB Z) (𝟙 _) (mapSpace.precomp eA Z)
    (by rw [← Canon.mapSpace.precomp_comp, ← Canon.mapSpace.precomp_comp, w])
    (by rw [SSet.const_comp, Category.id_comp, h])

/-- Isomorphic cells have the same fillers. -/
theorem isWeakEquivalence_fillersMap [IsIso eA] [IsIso eB] (w : eA ≫ i' = i ≫ eB)
    {x : (mapSpace A' Z) _⦋0⦌} {y : (mapSpace A Z) _⦋0⦌}
    (h : (mapSpace.precomp eA Z).app _ x = y) :
    Canon.IsWeakEquivalence (fillersMap w h) := by
  have isoP {X X' : J ⥤ SSet.{0}} (f : X ⟶ X') [IsIso f] : IsIso (mapSpace.precomp f Z) :=
    ⟨mapSpace.precomp (inv f) Z, by rw [← Canon.mapSpace.precomp_comp, IsIso.inv_hom_id,
      Canon.mapSpace.precomp_id], by rw [← Canon.mapSpace.precomp_comp, IsIso.hom_inv_id,
      Canon.mapSpace.precomp_id]⟩
  have := isoP eA
  have := isoP eB
  exact .of_isIso _

end Fillers

variable {O B R₁ R D : J ⥤ SSet.{0}} {i₀ : O ⟶ B} {bd : O ⟶ R₁} {r₁ : R₁ ⟶ R} {cell : B ⟶ R}

/-- Fillers of the near end with given values at the far one, as values on the boundary of the
paths. -/
def withFarEnd (sq : IsPushout bd i₀ r₁ cell) (c : (mapSpace R₁ Z) _⦋0⦌) :
    pullback (mapSpace.precomp i₀ Z) (SSet.const (X := Δ[0]) ((mapSpace.precomp bd Z).app _ c)) ⟶
      mapSpace R Z :=
  (Canon.mapSpace.isPullback_precomp sq Z).lift (pullback.snd _ _ ≫ SSet.const c)
    (pullback.fst _ _) (by rw [Category.assoc, SSet.const_comp, pullback.condition])

/-- At the far end these are the given values. -/
theorem withFarEnd_far (sq : IsPushout bd i₀ r₁ cell) (c : (mapSpace R₁ Z) _⦋0⦌) :
    withFarEnd sq c ≫ mapSpace.precomp r₁ Z = SSet.const c := by
  rw [withFarEnd, IsPullback.lift_fst, SSet.comp_const]

/-- At the near end these are the fillers. -/
theorem withFarEnd_near (sq : IsPushout bd i₀ r₁ cell) (c : (mapSpace R₁ Z) _⦋0⦌) :
    withFarEnd sq c ≫ mapSpace.precomp cell Z = pullback.fst _ _ := by
  rw [withFarEnd, IsPullback.lift_snd]

/-- **The pairs of fillers from the long box.**  If over the configuration `a` the boundary of the
paths is read up to homotopy as fillers `read` of the near end with the values `c` at the far one,
and both `e` and `read` are weak equivalences onto the fillers, the pairs of fillers over `a` are
contractible. -/
theorem isWeakEquivalence_toUnit_pairs_fibre_of_farEnd (hZ : IsInjectivelyFibrant Z)
    {A B' : J ⥤ SSet.{0}} {i : A ⟶ B'} [Mono i] [Mono i₀] [Mono r₁] {r : R ⟶ D} [Mono r]
    (sq : IsPushout bd i₀ r₁ cell) (hloc : Canon.IsWeakEquivalence (mapSpace.precomp (r₁ ≫ r) Z))
    {Q : SSet.{0}} {β : Q ⟶ mapSpace A Z} {φ : pullback β (mapSpace.precomp i Z) ⟶ mapSpace R Z}
    (a : Q _⦋0⦌) {G : SSet.{0}} [SSet.KanComplex G]
    {e : G ⟶ pullback (mapSpace.precomp i Z) (SSet.const (X := Δ[0]) (β.app _ a))}
    (he : Canon.IsWeakEquivalence e) {c : (mapSpace R₁ Z) _⦋0⦌}
    {read : G ⟶ pullback (mapSpace.precomp i₀ Z)
      (SSet.const (X := Δ[0]) ((mapSpace.precomp bd Z).app _ c))}
    (hread : Canon.IsWeakEquivalence read)
    (hψ : Canon.IsHomotopic (e ≫ fillersAt i β a ≫ φ) (read ≫ withFarEnd sq c)) :
    HigherCat.IsWeakEquivalence (toUnit (pullback
      (pullback.fst φ (mapSpace.precomp r Z) ≫ pullback.fst β (mapSpace.precomp i Z))
      (SSet.const (X := Δ[0]) a))) :=
  isWeakEquivalence_toUnit_pairs_fibre sq hZ a hloc he hψ
    (by rw [Category.assoc, withFarEnd_far, SSet.comp_const]) hread
    (by rw [Category.assoc, withFarEnd_near])

section Cube

variable {j : ℕ} {Z : Local.Diagram (j + 2)} {A B' O B R₁ R D : Local.Diagram (j + 2)}
  {i₀ : O ⟶ B} {bd : O ⟶ R₁} {r₁ : R₁ ⟶ R} {cell : B ⟶ R} {r : R ⟶ D} {i : A ⟶ B'}
  {eA : A ⟶ (shape (hullBoundary 1 (cubeIndex (j + 2)))).toDiagram}
  {eB : B' ⟶ mapSpace.corep (op (cubeIndex (j + 2)))}
  {eO : O ⟶ (shape (hullBoundary 1 (cubeIndex (j + 2)))).toDiagram}
  {eC : B ⟶ mapSpace.corep (op (cubeIndex (j + 2)))}

variable (o : (mapSpace (shape (cubeOld j)).toDiagram Z) _⦋0⦌)

/-- The maps out of the configuration over given old data. -/
abbrev regionOver : SSet.{0} :=
  pullback (mapSpace.precomp (shapeMap ((cubeOld_le j).trans (cubeCell_le j))) Z)
    (SSet.const (X := Δ[0]) o)

/-- The configurations over old data, in the upper left box. -/
def regionUpperLeft : regionOver o ⟶ pullback
    (mapSpace.precomp (shape (hullBoundary 1 (cubeIndex (j + 2)))).ι Z)
    (SSet.const (X := Δ[0]) ((mapSpace.precomp (faceBoxBoundary (cubeBox j upperLeftVertices)
      fun G hG ↦ (cubeBox_upperLeft.2.1 G).2 hG) Z).app _ o)) :=
  (pullback.congrHom (congrArg (mapSpace.precomp · Z)
    (Local.Sub.homOfLE_comp (shape_mono (cubeOld_le j)) (shape_mono (cubeCell_le j))).symm)
      rfl).hom ≫
      fibreAtBox (isPushout_cubeCell j) (shapeMap (cubeCell_le j)) o

/-- The configurations over old data, in the long box. -/
def regionLong : regionOver o ⟶ pullback
    (mapSpace.precomp (shape (hullBoundary 1 (cubeIndex (j + 2)))).ι Z)
    (SSet.const (X := Δ[0]) ((mapSpace.precomp (faceBoxBoundary (cubeBox j longVertices)
      fun G hG ↦ (cubeBox_long.2.1 G).2 hG) Z).app _ o)) :=
  (pullback.congrHom (congrArg (mapSpace.precomp · Z)
    (Local.Sub.homOfLE_comp (shape_mono (cubeOld_le_long j)) (shape_mono (cubeLong_le j))).symm)
      rfl).hom ≫ fibreAtBox (isPushout_cubeLong j) (shapeMap (cubeLong_le j)) o

variable {o}

/-- **Pairs of fillers over old data with a unit.**  Let `φ` read the boundary of the cell of
paths from configurations with a filler of `i`, and let `u` be a weak equivalence from the
configurations on old data `o` with a unit to the fillers of `i` over the configuration `a`, as
their upper left box when `a` has its boundary.  If through `u` this reading is homotopic to their
long box at the near end with `c` at the far end, the pairs of fillers over `a` are
contractible. -/
theorem isWeakEquivalence_toUnit_pairs_fibre_of_unit (hf : IsInjectivelyFibrant Z)
    (hS : IsNFoldSegal Z) (hc : SatisfiesCSS Z (Fin.last (j + 1))) [Mono i] [Mono i₀] [Mono r₁]
    [Mono r] [IsIso eO] [IsIso eC]
    (w₀ : eO ≫ (shape (hullBoundary 1 (cubeIndex (j + 2)))).ι = i₀ ≫ eC)
    (sq : IsPushout bd i₀ r₁ cell) (hloc : Canon.IsWeakEquivalence (mapSpace.precomp (r₁ ≫ r) Z))
    {Q : SSet.{0}} {β : Q ⟶ mapSpace A Z} {φ : pullback β (mapSpace.precomp i Z) ⟶ mapSpace R Z}
    (a : Q _⦋0⦌) (ho : SSet.π₀.mk o ∈ cubeUnitClasses (isPlane_plane hf hS hc))
    {u : regionOver o ⟶ pullback (mapSpace.precomp i Z) (SSet.const (X := Δ[0]) (β.app _ a))}
    (hu : Canon.IsWeakEquivalence u)
    {c : (mapSpace R₁ Z) _⦋0⦌}
    (hc₀ : (mapSpace.precomp eO Z).app _ ((mapSpace.precomp (faceBoxBoundary
      (cubeBox j longVertices) fun G hG ↦ (cubeBox_long.2.1 G).2 hG) Z).app _ o) =
        (mapSpace.precomp bd Z).app _ c)
    (hψ : Canon.IsHomotopic (u ≫ fillersAt i β a ≫ φ)
      (regionLong o ≫ fillersMap w₀ hc₀ ≫ withFarEnd sq c)) :
    HigherCat.IsWeakEquivalence (toUnit (pullback
      (pullback.fst φ (mapSpace.precomp r Z) ≫ pullback.fst β (mapSpace.precomp i Z))
      (SSet.const (X := Δ[0]) a))) := by
  have := Canon.mapSpace.kanComplex (X := (shape (cubeOld j)).toDiagram) hf
  have := Canon.kanComplex_point.{0}
  have := Canon.mapSpace.fibration_precomp
    (shapeMap ((cubeOld_le j).trans (cubeCell_le j))) hf
  have := Canon.fibration_pullback_snd
    (mapSpace.precomp (shapeMap ((cubeOld_le j).trans (cubeCell_le j))) Z)
    (SSet.const (X := Δ[0]) o)
  have : SSet.KanComplex (regionOver o) := isFibrant_of_fibration (pullback.snd _ _)
  have hread : Canon.IsWeakEquivalence (regionLong o ≫ fillersMap w₀ hc₀) :=
    ((Canon.IsWeakEquivalence.of_isIso _).comp
      (isWeakEquivalence_fibreAtCubeLong hf hS hc ho)).comp (isWeakEquivalence_fillersMap w₀ hc₀)
  exact isWeakEquivalence_toUnit_pairs_fibre_of_farEnd hf sq hloc a hu hread
    (by rw [Category.assoc]; exact hψ)

end Cube

end TangleGeneral.Values
