/-
Cells with given pointings are tested at the Segal maps.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.BrFusPart.Part.Products

/-!
# Pointed cells with given pointings and the Segal maps

Let a 1-cell of the pointed space at `⟨m⟩` carry a pointing of its 1-morphism between the points
of its ends. Its image along a map to `⟨1⟩` is valid at the image of this pointing as soon as the
images along the Segal maps are, and likewise a 2-cell with pointings of its sides is good at
their images. This is the test at the Segal maps of the classes of marked cells, whose pointings
are natural.

* `BraidedDualizability.RigidField.exists_isValid_image_iff`, `exists_isGood_image_iff`: the
  images.
* `BraidedDualizability.RigidField.isValidAlong_cell_of_segal`, `isGoodAlong_cell_of_segal`: the
  tests.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

noncomputable section

universe u

open CategoryTheory Bicategory Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace PrTensor
open CobordismLow.DimensionTwo.DualPart

namespace BraidedDualizability.FFT

/-- A pointing between edges with the same underlying edges as those of a pointing, with the same
arrow and the same images. -/
theorem exists_pointing_congr {W : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u}
    {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} {a b c a' b' c' : MarkedBicat h}
    {p : MarkedArr h a b} {q : MarkedArr h a c} {f : MarkedArr h b c}
    {p' : MarkedArr h a' b'} {q' : MarkedArr h a' c'} {f' : MarkedArr h b' c'}
    (ha : a = a') (hb : b = b') (hc : c = c') (hp : p.edge = p'.edge) (hq : q.edge = q'.edge)
    (hf : f.edge = f'.edge) (π : Pointing p q f) :
    ∃ π' : Pointing p' q' f', HoPoint.arrow π' = HoPoint.arrow π ∧
      ∀ {W' : SimplicialObject (SimplicialObject SSet.{u})} {S' : Type u}
        {σ' : W' _⦋0⦌ ⟶ discreteSpace S'} {h' : IsMarked σ'} (F : MarkMap h h'),
        HoPoint.arrow (mapPointing F π') = HoPoint.arrow (mapPointing F π) := by
  subst ha hb hc
  obtain rfl := markedArr_ext hp
  obtain rfl := markedArr_ext hq
  obtain rfl := markedArr_ext hf
  exact ⟨π, rfl, fun _ => rfl⟩

end BraidedDualizability.FFT

namespace BraidedDualizability.RigidField

open Reading LevelOne FramedPart

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {e : (A.obj (0 : ℕ)).Obj}
  {hP : BrTensPresentation.IsStrictAtUnitTwo P e} {R : SubBrTens k}

/-- The point at a vertex of a cell is a point at every image. -/
theorem isPointAt_cellPointAt {m : SegalGamma} {a b : ℕ}
    (z : (((pointed P hP R).obj m).obj (op (cellIndex 2 ⦋a⦌ ⦋b⦌))) _⦋0⦌) (v : Fin (a + 1)) :
    IsPointAt P hP R (cellPointAt P hP R z v) :=
  (mem_range_pointSpaceι P hP R).1 ⟨_, rfl⟩

variable {m : ℕ}

/-- The image of a cell at `⟨1⟩`. -/
abbrev imageOf {a b : ℕ} (φ : @Quiver.Hom SegalGamma _ m (1 : ℕ))
    (z : (((pointed P hP R).obj (m : SegalGamma)).obj (op (cellIndex 2 ⦋a⦌ ⦋b⦌))) _⦋0⦌) :
    (((pointed P hP R).obj (1 : ℕ)).obj (op (cellIndex 2 ⦋a⦌ ⦋b⦌))) _⦋0⦌ :=
  imagePoint φ z

/-- The 1-morphism out of the unit at a vertex of a cell. -/
abbrev cellPointArr {a b : ℕ}
    (z : (((pointed P hP R).obj (m : SegalGamma)).obj (op (cellIndex 2 ⦋a⦌ ⦋b⦌))) _⦋0⦌)
    (v : Fin (a + 1)) : baseObj P e (m : SegalGamma) ⟶ cellEnd P hP R z v :=
  pointArr (P.symmetricMonoidal.1 (m : SegalGamma)).1 (cellPointAt P hP R z v)

/-- The image of a 1-morphism between the ends of the points of a cell. -/
abbrev imageArr {a b : ℕ}
    (z : (((pointed P hP R).obj (m : SegalGamma)).obj (op (cellIndex 2 ⦋a⦌ ⦋b⦌))) _⦋0⦌)
    {v w : Fin (a + 1)} (φ : @Quiver.Hom SegalGamma _ m (1 : ℕ))
    (g : cellEnd P hP R z v ⟶ cellEnd P hP R z w) :
    vertexEnd P hP R (imageOf φ z) v ⟶ vertexEnd P hP R (imageOf φ z) w :=
  (imageHom (gammaMarkMap P.symmetricMonoidal φ) (obj_cellEnd φ z v) (obj_cellEnd φ z w)).obj g

/-- The image of a pointing between the points of a cell. -/
theorem exists_imagePointing {a b : ℕ}
    {z : (((pointed P hP R).obj (m : SegalGamma)).obj (op (cellIndex 2 ⦋a⦌ ⦋b⦌))) _⦋0⦌}
    {v w : Fin (a + 1)} (φ : @Quiver.Hom SegalGamma _ m (1 : ℕ))
    {g : cellEnd P hP R z v ⟶ cellEnd P hP R z w}
    (π : cellPointArr z w ⟶ cellPointArr z v ≫ g) :
    ∃ π' : unitArr P hP (vertexPointAt P hP R (imageOf φ z) w) ⟶
        unitArr P hP (vertexPointAt P hP R (imageOf φ z) v) ≫ imageArr z φ g,
      HoPoint.arrow π' =
        HoPoint.arrow (FFT.mapPointing (gammaMarkMap P.symmetricMonoidal φ) π) := by
  obtain ⟨π', hπ, -⟩ := FFT.exists_pointing_congr (obj_baseObj_one P hP φ) (obj_cellEnd φ z v)
    (obj_cellEnd φ z w) (p' := unitArr P hP (vertexPointAt P hP R (imageOf φ z) v))
    (q' := unitArr P hP (vertexPointAt P hP R (imageOf φ z) w)) (f' := imageArr z φ g)
    (congrArg MarkedArr.edge (baseImage_cellPointAt φ z v))
    (congrArg MarkedArr.edge (baseImage_cellPointAt φ z w)) rfl
    (FFT.mapPointing (gammaMarkMap P.symmetricMonoidal φ) π)
  exact ⟨π', hπ⟩

/-- The image of a 1-cell is valid at the image of a pointing exactly when that image is valid. -/
theorem exists_isValid_image_iff
    {z : (((pointed P hP R).obj (m : SegalGamma)).obj (op arrShape)) _⦋0⦌}
    (π : cellPointArr z 1 ⟶ cellPointArr z 0 ≫ cellArr z)
    (φ : @Quiver.Hom SegalGamma _ m (1 : ℕ)) :
    (∃ (f : vertexEnd P hP R (imageOf φ z) 0 ⟶ vertexEnd P hP R (imageOf φ z) 1)
      (π' : unitArr P hP (vertexPointAt P hP R (imageOf φ z) 1) ⟶
        unitArr P hP (vertexPointAt P hP R (imageOf φ z) 0) ≫ f),
      f.edge = repointedPin (imageOf φ z) ∧
        HoPoint.arrow π' =
          HoPoint.arrow (FFT.mapPointing (gammaMarkMap P.symmetricMonoidal φ) π) ∧
        IsValid P (markedComparison P.complete) R π') ↔ IsValidAlong P hP R π φ := by
  have he : (imageArr z φ (cellArr z)).edge = repointedPin (imageOf φ z) :=
    (repointedPin_imagePoint φ z).symm
  constructor
  · rintro ⟨f, π', hf, hπ, h⟩
    obtain rfl : f = imageArr z φ (cellArr z) := FFT.markedArr_ext (hf.trans he.symm)
    exact (isValid_iff_isValidAlong (obj_cellEnd φ z 0) (obj_cellEnd φ z 1) π π'
      (baseImage_cellPointAt φ z 0) (baseImage_cellPointAt φ z 1) rfl hπ).1 h
  · intro h
    obtain ⟨π', hπ⟩ := exists_imagePointing φ π
    exact ⟨_, π', he, hπ, (isValid_iff_isValidAlong (obj_cellEnd φ z 0) (obj_cellEnd φ z 1) π π'
      (baseImage_cellPointAt φ z 0) (baseImage_cellPointAt φ z 1) rfl hπ).2 h⟩

/-- The image of the 2-morphism of a 2-cell. -/
theorem exists_imageCell
    {z : (((pointed P hP R).obj (m : SegalGamma)).obj (op squareShape)) _⦋0⦌}
    {μ : squareSide z 0 ⟶ squareSide z 1} (hμ : HoPoint.arrow μ = HoArrow.ofEdge (repointedPin z))
    (φ : @Quiver.Hom SegalGamma _ m (1 : ℕ)) :
    ∃ ν : imageArr z φ (squareSide z 0) ⟶ imageArr z φ (squareSide z 1),
      HoPoint.arrow ν = HoArrow.ofEdge (repointedPin (imageOf φ z)) ∧
        HoPoint.arrow ν = HoPoint.arrow ((gammaMarkMap P.symmetricMonoidal φ).cell μ) := by
  refine ⟨(imageHom (gammaMarkMap P.symmetricMonoidal φ) (obj_cellEnd φ z 0)
    (obj_cellEnd φ z 1)).map μ, ?_, rfl⟩
  rw [repointedPin_imagePoint]
  refine Eq.trans ?_ (HoArrow.map_ofEdge _ _)
  rw [← hμ]
  show HoPoint.arrow ((gammaMarkMap P.symmetricMonoidal φ).cell μ) = _
  erw [IsPinned.arrow_mapCell]
  rfl

/-- The image of a 2-cell is good at the images of pointings exactly when that image is good. -/
theorem exists_isGood_image_iff
    {z : (((pointed P hP R).obj (m : SegalGamma)).obj (op squareShape)) _⦋0⦌}
    {μ : squareSide z 0 ⟶ squareSide z 1} (hμ : HoPoint.arrow μ = HoArrow.ofEdge (repointedPin z))
    (π : cellPointArr z 1 ⟶ cellPointArr z 0 ≫ squareSide z 0)
    (σ : cellPointArr z 1 ⟶ cellPointArr z 0 ≫ squareSide z 1)
    (φ : @Quiver.Hom SegalGamma _ m (1 : ℕ)) :
    (∃ (f f' : vertexEnd P hP R (imageOf φ z) 0 ⟶ vertexEnd P hP R (imageOf φ z) 1)
      (μ' : f ⟶ f') (π' : unitArr P hP (vertexPointAt P hP R (imageOf φ z) 1) ⟶
        unitArr P hP (vertexPointAt P hP R (imageOf φ z) 0) ≫ f)
      (σ' : unitArr P hP (vertexPointAt P hP R (imageOf φ z) 1) ⟶
        unitArr P hP (vertexPointAt P hP R (imageOf φ z) 0) ≫ f'),
      HoPoint.arrow μ' = HoArrow.ofEdge (repointedPin (imageOf φ z)) ∧
        HoPoint.arrow π' =
          HoPoint.arrow (FFT.mapPointing (gammaMarkMap P.symmetricMonoidal φ) π) ∧
        HoPoint.arrow σ' =
          HoPoint.arrow (FFT.mapPointing (gammaMarkMap P.symmetricMonoidal φ) σ) ∧
        IsGood P (markedComparison P.complete) R π' σ'
          (unitArr P hP (vertexPointAt P hP R (imageOf φ z) 0) ◁ μ')) ↔
      IsGoodAlong P hP R π σ (cellPointArr z 0 ◁ μ) φ := by
  obtain ⟨ν, hν, hν'⟩ := exists_imageCell hμ φ
  have key := fun π' σ' hπ hσ => isGood_iff_isGoodAlong (R := R) (obj_cellEnd φ z 0)
    (obj_cellEnd φ z 1)
    π σ μ π' σ' ν (baseImage_cellPointAt φ z 0) (baseImage_cellPointAt φ z 1) rfl rfl hπ hσ hν'
  constructor
  · rintro ⟨f, f', μ', π', σ', hμ', hπ, hσ, h⟩
    have e := hμ'.trans hν.symm
    obtain rfl : f = imageArr z φ (squareSide z 0) :=
      FFT.markedArr_ext (congrArg HoArrow.src e)
    obtain rfl : f' = imageArr z φ (squareSide z 1) :=
      FFT.markedArr_ext (congrArg HoArrow.tgt e)
    obtain rfl : μ' = ν := HoPoint.arrow_injective e
    intro y' hb
    exact (key π' σ' hπ hσ).1 h hb
  · intro h
    obtain ⟨π', hπ⟩ := exists_imagePointing φ π
    obtain ⟨σ', hσ⟩ := exists_imagePointing φ σ
    exact ⟨_, _, ν, π', σ', hν, hπ, hσ, (key π' σ' hπ hσ).2 h⟩

variable (hC : Closed P (markedComparison P.complete) R)
include hC

/-- **A 1-cell valid at the Segal images of a pointing is valid at every image.** -/
theorem isValidAlong_cell_of_segal
    {z : (((pointed P hP R).obj (m : SegalGamma)).obj (op arrShape)) _⦋0⦌}
    (π : cellPointArr z 1 ⟶ cellPointArr z 0 ≫ cellArr z)
    (h : ∀ β, IsValidAlong P hP R π (SegalGamma.segalMorphism m β))
    (φ : @Quiver.Hom SegalGamma _ m (1 : ℕ)) : IsValidAlong P hP R π φ :=
  isValidAlong_of_segal hC
    (fun φ _ hb => isPoint_baseImage_of_edge (isPointAt_cellPointAt z 1) rfl φ hb) h φ

/-- **A 2-cell good at the Segal images of two pointings is good at every image.** -/
theorem isGoodAlong_cell_of_segal
    {z : (((pointed P hP R).obj (m : SegalGamma)).obj (op squareShape)) _⦋0⦌}
    {μ : squareSide z 0 ⟶ squareSide z 1}
    (π : cellPointArr z 1 ⟶ cellPointArr z 0 ≫ squareSide z 0)
    (σ : cellPointArr z 1 ⟶ cellPointArr z 0 ≫ squareSide z 1)
    (h : ∀ β, IsGoodAlong P hP R π σ (cellPointArr z 0 ◁ μ) (SegalGamma.segalMorphism m β))
    (φ : @Quiver.Hom SegalGamma _ m (1 : ℕ)) :
    IsGoodAlong P hP R π σ (cellPointArr z 0 ◁ μ) φ :=
  isGoodAlong_of_segal hC
    (fun φ _ hb => isPoint_baseImage_of_edge (isPointAt_cellPointAt z 1) rfl φ hb) h φ

end BraidedDualizability.RigidField

end
