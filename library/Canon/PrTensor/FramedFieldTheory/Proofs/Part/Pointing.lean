/-
Pointings of 1-morphisms between pointed objects of a homotopy bicategory.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.MapFunctor

/-!
# Pointings

In the homotopy bicategory of a marked space let `p : a ⟶ b` and `q : a ⟶ c` be points of two
objects. A pointing of `f : b ⟶ c` is a cell from `q` to the composite of `p` and `f`: for
algebras, the unit of the algebra as a map of modules. Pointings compose, are carried by cells
of the 1-morphisms and by maps of marked spaces, and these operations are associative, unital
and natural. The images of pointings under a composite of maps are the images of the images, as
equalities, so pointings are a strict functor of the marked space.

## Main definitions and results

* `BraidedDualizability.FFT.Pointing`, `moveTo`, `compPointing`, `idPointing`, `mapPointing`
* `BraidedDualizability.FFT.compPointing_assoc`
* `BraidedDualizability.FFT.mapPointing_compPointing`
* `BraidedDualizability.FFT.mapPointing_markMapComp`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart

namespace BraidedDualizability.FFT

variable {W : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} {a b c d e : MarkedBicat h}
  {p : MarkedArr h a b} {q : MarkedArr h a c} {r : MarkedArr h a d} {s : MarkedArr h a e}
  {f f' f'' : MarkedArr h b c} {g g' : MarkedArr h c d} {k : MarkedArr h d e}

/-- A pointing of `f`, between objects with the points `p` and `q`. -/
abbrev Pointing (p : MarkedArr h a b) (q : MarkedArr h a c) (f : MarkedArr h b c) : Type u :=
  q.point ⟶ (compArr p f).point

/-- A pointing moved along a cell of the 1-morphism. -/
noncomputable def moveTo (π : Pointing p q f) (φ : f.point ⟶ f'.point) : Pointing p q f' :=
  π ≫ horCell (𝟙 p.point) φ

/-- The composite of two pointings. -/
noncomputable def compPointing (π : Pointing p q f) (π' : Pointing q r g) :
    Pointing p r (compArr f g) :=
  π' ≫ horCell π (𝟙 g.point) ≫ (assocIso p f g).hom

/-- The pointing of an identity. -/
noncomputable def idPointing (p : MarkedArr h a b) : Pointing p p (idArr b) :=
  (rightUnitorIso p).inv

/-- Moving along the identity changes nothing. -/
theorem moveTo_id (π : Pointing p q f) : moveTo π (𝟙 f.point) = π := by
  rw [moveTo, horCell_id, Category.comp_id]

/-- Moving along two cells is moving along their composite. -/
theorem moveTo_moveTo (π : Pointing p q f) (φ : f.point ⟶ f'.point) (φ' : f'.point ⟶ f''.point) :
    moveTo (moveTo π φ) φ' = moveTo π (φ ≫ φ') := by
  rw [moveTo, moveTo, moveTo, Category.assoc, horCell_comp, Category.comp_id]

/-- Composites move with the first factor. -/
theorem compPointing_moveTo_left (π : Pointing p q f) (π' : Pointing q r g)
    (φ : f.point ⟶ f'.point) :
    compPointing (moveTo π φ) π' = moveTo (compPointing π π') (horCell φ (𝟙 g.point)) := by
  simp only [compPointing, moveTo, Category.assoc]
  rw [← assocIso_naturality, ← Category.assoc (horCell π _), horCell_comp, Category.comp_id]

/-- Composites move with the second factor. -/
theorem compPointing_moveTo_right (π : Pointing p q f) (π' : Pointing q r g)
    (ψ : g.point ⟶ g'.point) :
    compPointing π (moveTo π' ψ) = moveTo (compPointing π π') (horCell (𝟙 f.point) ψ) := by
  simp only [compPointing, moveTo, Category.assoc]
  rw [← assocIso_naturality, ← Category.assoc (horCell π (𝟙 g.point)), horCell_comp,
    ← Category.assoc (horCell (𝟙 q.point) ψ), horCell_comp]
  simp [horCell_id]

/-- Composition of pointings is associative. -/
theorem compPointing_assoc (π : Pointing p q f) (π' : Pointing q r g) (π'' : Pointing r s k) :
    moveTo (compPointing (compPointing π π') π'') (assocIso f g k).hom =
      compPointing π (compPointing π' π'') := by
  simp only [compPointing, moveTo, Category.assoc]
  rw [← horCell_id g k, ← reassoc_of% assocIso_naturality π (𝟙 g.point) (𝟙 k.point),
    ← markedPentagon p f g k]
  simp only [← Category.assoc]
  simp [horCell_comp]

/-- The identity is a unit on the left. -/
theorem compPointing_id_left (π : Pointing p q f) :
    moveTo (compPointing (idPointing p) π) (leftUnitorIso f).hom = π := by
  simp only [compPointing, moveTo, idPointing, Category.assoc]
  rw [markedTriangle, horCell_comp, Iso.inv_hom_id, Category.comp_id, horCell_id,
    Category.comp_id]

/-- The identity is a unit on the right. -/
theorem compPointing_id_right (π : Pointing p q f) :
    moveTo (compPointing π (idPointing q)) (rightUnitorIso f).hom = π := by
  simp only [compPointing, moveTo, idPointing, Category.assoc]
  have w : (assocIso p f (idArr c)).hom ≫ horCell (𝟙 p.point) (rightUnitorIso f).hom =
      (rightUnitorIso (compArr p f)).hom := by
    refine Eq.trans (congrArg (_ ≫ ·)
      (Bicategory.whiskerLeft_rightUnitor (B := MarkedBicat h) p f)) ?_
    exact (assocIso p f (idArr c)).hom_inv_id_assoc _
  rw [w, rightUnitorIso_naturality, Iso.inv_hom_id_assoc]

section Map

variable {W' W'' : SimplicialObject (SimplicialObject SSet.{u})} {S' S'' : Type u}
  {σ' : W' _⦋0⦌ ⟶ discreteSpace S'} {h' : IsMarked σ'} {σ'' : W'' _⦋0⦌ ⟶ discreteSpace S''}
  {h'' : IsMarked σ''} (F : MarkMap h h') (G : MarkMap h' h'')

/-- The image of a pointing. -/
noncomputable def mapPointing (π : Pointing p q f) : Pointing (F.arr p) (F.arr q) (F.arr f) :=
  F.cell π ≫ F.compCell p f

/-- Images of moved pointings are moved images. -/
theorem mapPointing_moveTo (π : Pointing p q f) (φ : f.point ⟶ f'.point) :
    mapPointing F (moveTo π φ) = moveTo (mapPointing F π) (F.cell φ) := by
  rw [mapPointing, mapPointing, moveTo, moveTo, F.cell_comp, Category.assoc, F.cell_horCell,
    F.cell_id, Category.assoc]

/-- Images of composites are composites of images. -/
theorem mapPointing_compPointing (π : Pointing p q f) (π' : Pointing q r g) :
    moveTo (mapPointing F (compPointing π π')) (F.compCell f g) =
      compPointing (mapPointing F π) (mapPointing F π') := by
  simp only [mapPointing, compPointing, moveTo, F.cell_comp, Category.assoc]
  rw [F.cell_assocIso, reassoc_of% F.cell_horCell π (𝟙 g.point), F.cell_id]
  simp only [← Category.assoc]
  simp [horCell_comp]

/-- The image of the pointing of an identity is the pointing of the identity. -/
theorem mapPointing_idPointing (p : MarkedArr h a b) :
    mapPointing F (idPointing p) = moveTo (idPointing (F.arr p)) (inv (F.idCell b)) := by
  have key : F.cell (rightUnitorIso p).inv ≫ F.compCell p (idArr b) ≫
      horCell (𝟙 (F.arr p).point) (F.idCell b) ≫ (rightUnitorIso (F.arr p)).hom = 𝟙 _ := by
    rw [← F.cell_rightUnitorIso, ← F.cell_comp, Iso.inv_hom_id, F.cell_id]
  have w : horCell (𝟙 (F.arr p).point) (F.idCell b) ≫
      horCell (𝟙 (F.arr p).point) (inv (F.idCell b)) = 𝟙 _ := by
    rw [horCell_comp, Category.comp_id, IsIso.hom_inv_id, horCell_id]
  have := congrArg
    (· ≫ (rightUnitorIso (F.arr p)).inv ≫ horCell (𝟙 (F.arr p).point) (inv (F.idCell b))) key
  simpa [moveTo, mapPointing, idPointing, w] using this

/-- The composite of two maps of marked spaces. -/
noncomputable def markMapComp : MarkMap h h'' where
  space := F.space ≫ G.space
  marks x := G.marks (F.marks x)
  markOf_mapPoint x :=
    (G.markOf_mapPoint (mapPoint F.space x)).trans (congrArg G.marks (F.markOf_mapPoint x))

omit h in
/-- The image of an image of a cell is the image under the composite. -/
theorem mapCell_mapCell (hW : IsPinned W) (hW' : IsPinned W') (hW'' : IsPinned W'') (φ : W ⟶ W')
    (ψ : W' ⟶ W'') {n : ℕ} {x y : levelPoint W n} {x' y' : levelPoint W' n}
    {x'' y'' : levelPoint W'' n} (hx : mapPoint φ x = x') (hy : mapPoint φ y = y')
    (hx' : mapPoint ψ x' = x'') (hy' : mapPoint ψ y' = y'')
    (gx : mapPoint (φ ≫ ψ) x = x'') (gy : mapPoint (φ ≫ ψ) y = y'') (α : hW.Cell x y) :
    hW'.mapCell hW'' ψ hx' hy' (hW.mapCell hW' φ hx hy α) =
      hW.mapCell hW'' (φ ≫ ψ) gx gy α := by
  apply HoPoint.arrow_injective
  rw [IsPinned.arrow_mapCell, IsPinned.arrow_mapCell, IsPinned.arrow_mapCell, HoArrow.map_map]
  rfl

/-- The comparison of composites of a composite is the composite of the comparisons. -/
theorem compCell_markMapComp (p : MarkedArr h a b) (f : MarkedArr h b c) :
    (markMapComp F G).compCell p f = G.cell (F.compCell p f) ≫ G.compCell (F.arr p) (F.arr f) := by
  have hc : G.cell (F.compCell p f) =
      h'.isPinned.mapCell h''.isPinned G.space rfl (IsPinned.mapPoint_edgeOf G.space _ 0 2)
          (F.sideCell (filler p f) 0 2) ≫
        G.toArr (bracket (ω := mapPoint F.space (filler p f)) (i := 0) (j := 1) (k := 2)
          (by decide) (by decide) (F.toArr (fillerFirst p f).hom)
          (F.toArr (fillerSecond p f).hom)) :=
    h'.isPinned.mapCell_comp h''.isPinned G.space _ _
  refine Eq.symm ((congrArg (· ≫ _) hc).trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (G.toArr_bracket _ _ _ _)).trans (Eq.symm ?_))))
  refine congrArg₂ (· ≫ ·) (mapCell_mapCell _ _ _ _ _ _ _ _ _ _ _ _).symm ?_
  exact congrArg₂ (bracket _ _) (mapCell_mapCell _ _ _ _ _ _ _ _ _ _ _ _).symm
    (mapCell_mapCell _ _ _ _ _ _ _ _ _ _ _ _).symm

/-- The image under a composite is the image of the image. -/
theorem mapPointing_markMapComp (π : Pointing p q f) :
    mapPointing (markMapComp F G) π = mapPointing G (mapPointing F π) := by
  simp only [mapPointing]
  rw [compCell_markMapComp, G.cell_comp, Category.assoc]
  exact congrArg (· ≫ _) (mapCell_mapCell _ _ _ _ _ _ _ _ _ _ _ _).symm

end Map

end BraidedDualizability.FFT
