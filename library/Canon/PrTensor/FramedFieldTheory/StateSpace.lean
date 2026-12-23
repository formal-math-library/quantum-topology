/-
The vector space that a framed field theory with values in a Morita category of tensor
categories assigns to a closed manifold of top dimension, and the action of the framed mapping
class group on it.
-/
import Canon.Lemmas.BraidedDualizability.FramedMonodromy.Theories
import Canon.Lemmas.BraidedDualizability.FramedMonodromy.LoopEquivalence
import Canon.Lemmas.PrTensor.FramedBordismLoop
import Canon.Manifold.ClosedTangentFramed
import Canon.PrTensor.FramedFieldTheory
import Mathlib.CategoryTheory.InducedCategory
import Mathlib.RepresentationTheory.Basic

/-!
# State spaces of framed field theories

A framed field theory with values in `Tens` or `BrTens` sends a closed framed manifold of top
dimension to a top endomorphism of the unit. For a presentation strict at the unit these are the
cocontinuous linear endofunctors of the category of vector spaces, and such an endofunctor has a
vector space, its value at the field. Paths of closed manifolds act on this space, and so does
the framed mapping class group, through the mapping loops of its classes.

## Main definitions

* `PrTensor.FramedBordism.Marked X`: a point of the space of embeddings of the closed framed
  manifold `X`, with the bordism under it.
* `PrTensor.FramedBordism.surfaceCell m`, `PrTensor.FramedBordism.threeManifoldCell m`: its
  closed cell.
* `PrTensor.FramedBordism.SurfaceLoop m a`, `PrTensor.FramedBordism.ThreeManifoldLoop m a`: a
  loop of closed manifolds at `m` that is a mapping loop of the class `a`.
* `PrTensor.TensPresentation.valueEndofunctor hP Z`,
  `PrTensor.BrTensPresentation.valueEndofunctor hP Z`: the endofunctor of the category of vector
  spaces that is the value of `Z` at a closed cell of top dimension, functorially.
* `PrTensor.TensPresentation.stateSpace hP Z m`,
  `PrTensor.BrTensPresentation.stateSpace hP Z m`: the vector space of a closed framed
  manifold of dimension 2 or 3.
* `PrTensor.TensPresentation.monodromy hP Z l`,
  `PrTensor.BrTensPresentation.monodromy hP Z l`: the endomorphism of a mapping loop.
* `PrTensor.TensPresentation.mappingClassAction hP Z m`,
  `PrTensor.BrTensPresentation.mappingClassAction hP Z m`: the action of its framed mapping
  class group.
-/

universe v u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace TensorCat
open HigherBord BraidedDualizability
open scoped Manifold ContDiff

noncomputable section

namespace PrTensor

/-- The monoid structure of the framed mapping classes of a closed framed manifold. -/
local instance framedMCGMonoid {n : ℕ} {H : Type} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
    (X : Manifold.ClosedTangentFramed I) : Monoid (Manifold.FramedMCG X.isTangentFraming) :=
  inferInstance

variable {k : Type u} [Field k]

section ReadValue

variable {X Y : NUpleSimplicialSpace.{v} 1} {C : Type*} [Category C]

/-- Values carried by a map `f`, read through an equivalence `L`. -/
def readValue (f : X ⟶ Y) (L : C ⥤ hoCat Y) [L.IsEquivalence] : hoCat X ⥤ C :=
  hoCat.map f ⋙ L.inv

end ReadValue

/-- The representation by a map to endomorphisms that keeps products and the unit. -/
def representationOfMap {G M : Type*} [Monoid G] [AddCommGroup M] [Module k M]
    (f : G → Module.End k M) (h_one : f 1 = 1) (h_mul : ∀ a b, f (a * b) = f a * f b) :
    Representation k G M :=
  ⟨⟨f, h_one⟩, h_mul⟩

namespace TensPresentation

/-- Evaluation of endofunctors of the category of vector spaces and their transformations at
the field. -/
def evalAtField : (unitBimod k ⟶ unitBimod k) ⥤ ModuleCat.{u} k where
  obj g := unitValue g
  map η := η.1.app (ModuleCat.of k k)
  map_id _ := rfl
  map_comp _ _ := rfl

variable {F A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3} {P : TensPresentation k A}
  {e : (A.obj (0 : ℕ)).Obj}

/-- The space of arrows between the identities of the unit is the looping at the unit. -/
theorem unitSpace_eq (hP : P.IsStrictAtUnit e) :
    ((A.obj (1 : ℕ)).homSpace (P.obj (BrTensCat.vect k).toTensCat)
      (P.obj (BrTensCat.vect k).toTensCat)).homSpace (P.one (unitBimod k)) (P.one (unitBimod k)) =
      iteratedLooping 2 (n := 1) (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ)) :=
  IsStrictAtUnit.homSpace_eq_iteratedLooping hP

/-- The endofunctors of the category of vector spaces as values of field theories at closed
surfaces: the loops of their labels at the unit, brought to the closed cells of the resolution
of the target. -/
def unitLoops (hP : P.IsStrictAtUnit e) :
    (unitBimod k ⟶ unitBimod k) ⥤
      hoCat (closedCells 2 (n := 1) (symmMonoidalFun.resolution A)) :=
  let L := hoCat.map (eqToHom (unitSpace_eq hP) ≫ symmMonoidalFun.loopComparison 2 (n := 1) A e)
  { obj g := L.obj (hoCat.mk (P.two g))
    map η := L.map (hoCat.homMk (P.three η))
    map_id g := FFT.map_homMk_eq_id _ (P.three_id g)
    map_comp η θ := FFT.map_homMk_comp _ (P.three_comp η θ) }

/-- The values at closed surfaces are exactly the endofunctors of the category of vector
spaces and their transformations. -/
instance isEquivalence_unitLoops (hP : P.IsStrictAtUnit e) : (unitLoops hP).IsEquivalence :=
  have := FFT.isEquivalence_hoCatMap_loopComparison 2 e
    (fun m L => (P.complete_values m).2.1 L.unop)
    P.symmetricMonoidal.isWeakEquivalence_toUnit_obj_zero P.complete
  FFT.isEquivalence_of_labels (unitSpace_eq hP) (symmMonoidalFun.loopComparison 2 (n := 1) A e)
    (FFT.isSegalSpace_zeroSlice_of_isNFoldSegal
      (P.complete.iteratedLooping 2 (n := 1) (gammaBase A e (1 : ℕ))).1)
    P.two (fun η => P.three η) (unitLoops hP).map_id (unitLoops hP).map_comp P.two_essSurj
    P.three_surjective P.three_injective

/-- The values of a theory on closed 2-morphisms: for a point `Z` of the space of symmetric
monoidal functors to `Tens`, a closed 2-morphism of the source, an endomorphism of the identity
of the unit, goes to its value, an endomorphism of the identity of the unit of the target, as in
Remark 1.1.6, and a morphism of closed 2-morphisms to the morphism of values. For a presentation
`P` strict at the unit `e` such values are exactly the cocontinuous linear endofunctors of the
category of vector spaces, their morphisms the transformations.

See more: ben-zvi-sakellaridis-venkatesh-relative p.415
See more: brochier-jordan-snyder-dualizability p.10
See more: lurie-classification-tft-cobordism-hypothesis p.4
See more: brochier-jordan-snyder-dualizability p.4
Convention: ΩZ of Remark 1.2.8 two levels down as a functor, its tensor structure not recorded: Z(M) of Remark 1.1.6 for closed cells of any source F, e.g. framed bordisms; read on Ω²Tens by the endofunctor whose cell under a presentation strict at the unit is equivalent; one inverse fixed, any two isomorphic. -/
def valueEndofunctor (hP : P.IsStrictAtUnit e)
    (Z : (symmMonoidalFun F A).Obj) :
    hoCat (closedCells 2 (n := 1) F) ⥤ (unitBimod k ⟶ unitBimod k) :=
  have : (unitLoops hP).IsEquivalence := isEquivalence_unitLoops hP
  readValue (symmMonoidalFun.closedCellsValue _ Z) (unitLoops hP)

end TensPresentation

namespace BrTensPresentation

open IsScalarValue (unitObj unitOne unitTwo)

/-- The cocontinuous linear endofunctors of the category of vector spaces that are 3-morphisms
of the sub-4-category `S`, with all transformations between them. -/
abbrev UnitEndofunctor (S : SubBrTens k) :=
  InducedCategory _ (Subtype.val : S.Three (unitTwo S) (unitTwo S) → _)

variable {S : SubBrTens k}

/-- Evaluation at the field of these endofunctors and their transformations. -/
def evalAtField : UnitEndofunctor S ⥤ ModuleCat.{u} k where
  obj g := unitValue g.1
  map η := η.hom.1.app (ModuleCat.of k k)
  map_id _ := rfl
  map_comp _ _ := rfl

variable {F A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  {P : BrTensPresentation S A} {e : (A.obj (0 : ℕ)).Obj}

/-- The space of arrows between the identities of the unit is the looping at the unit. -/
theorem unitSpace_eq (hP : IsStrictAtUnitTwo P e) :
    (((A.obj (1 : ℕ)).homSpace (P.obj (unitObj S)) (P.obj (unitObj S))).homSpace
      (P.one (unitOne S)) (P.one (unitOne S))).homSpace (P.two (unitTwo S)) (P.two (unitTwo S)) =
      iteratedLooping 3 (n := 1) (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ)) :=
  IsStrictAtUnitTwo.homSpace_eq_iteratedLooping hP

/-- The endofunctors of the category of vector spaces as values of field theories at closed
3-manifolds: the loops of their labels, as closed cells of the resolution of the target. -/
def unitLoops (hP : IsStrictAtUnitTwo P e) :
    UnitEndofunctor S ⥤ hoCat (closedCells 3 (symmMonoidalFun.resolution A)) :=
  let L := hoCat.map (eqToHom (unitSpace_eq hP) ≫ symmMonoidalFun.loopComparison 3 A e)
  { obj g := L.obj (hoCat.mk (P.three g))
    map η := L.map (hoCat.homMk (P.four η.hom))
    map_id g := FFT.map_homMk_eq_id _ (P.four_id g)
    map_comp η θ := FFT.map_homMk_comp _ (P.four_comp η.hom θ.hom) }

/-- The values at closed 3-manifolds are exactly the endofunctors of the category of vector
spaces and their transformations. -/
instance isEquivalence_unitLoops (hP : IsStrictAtUnitTwo P e) : (unitLoops hP).IsEquivalence :=
  have := FFT.isEquivalence_hoCatMap_loopComparison 3 e
    (fun m L => (P.complete_values m).2.1 L.unop)
    P.symmetricMonoidal.isWeakEquivalence_toUnit_obj_zero P.complete
  FFT.isEquivalence_of_labels (unitSpace_eq hP) (symmMonoidalFun.loopComparison 3 (n := 1) A e)
    (FFT.isSegalSpace_zeroSlice_of_isNFoldSegal
      (P.complete.iteratedLooping 3 (n := 1) (gammaBase A e (1 : ℕ))).1)
    (C := UnitEndofunctor S) P.three
    (fun {g g'} η => P.four (f := g) (g := g') (InducedCategory.Hom.hom η))
    (unitLoops hP).map_id (unitLoops hP).map_comp P.three_essSurj
    (fun w => (P.four_surjective w).elim fun η hη => ⟨⟨η⟩, hη⟩)
    fun η θ h => InducedCategory.hom_ext (P.four_injective η.hom θ.hom h)

/-- The values of a theory on closed 3-morphisms: for a point `Z` of the space of symmetric
monoidal functors to `BrTens` or its sub-4-category `S`, a closed 3-morphism of the source, an
endomorphism of identities of the unit, goes to its value, an endomorphism of identities of the
unit of the target, as in Remark 1.1.6, and a morphism of closed 3-morphisms to the morphism of
values. For a presentation `P` strict up to dimension 2 at the unit `e` such values are exactly
the cocontinuous linear endofunctors of the category of vector spaces in `S`, their morphisms the
transformations.

See more: brochier-jordan-snyder-dualizability p.10
See more: lurie-classification-tft-cobordism-hypothesis p.4
See more: brochier-jordan-snyder-dualizability p.5
See more: ben-zvi-sakellaridis-venkatesh-relative p.415
Convention: ΩZ of Remark 1.2.8 three levels down as a functor, its tensor structure not recorded: Z(M) of Remark 1.1.6 for closed cells of any source F, e.g. framed bordisms; read on Ω³S by the endofunctor whose cell under a presentation strict at the unit is equivalent; one inverse fixed, any two isomorphic. -/
def valueEndofunctor (hP : IsStrictAtUnitTwo P e)
    (Z : (symmMonoidalFun F A).Obj) :
    hoCat (closedCells 3 (n := 1) F) ⥤ UnitEndofunctor S :=
  have : (unitLoops hP).IsEquivalence := isEquivalence_unitLoops hP
  readValue (symmMonoidalFun.closedCellsValue _ Z) (unitLoops hP)

end BrTensPresentation

namespace FramedBordism

/-- A point of the total space of the bundle in the proof of Proposition 8.17, for the closed
framed `n`-manifold `X`: a neat embedding `embedding` of `X` in some `ℝ^r × ℝ^n`, and the bordism
`vertex` of level `(1, …, 1)` under it, whose manifold is its image with the framing carried
from `X`. Up to filling up with zeros these embeddings are the space of neat embeddings in
`ℝ^∞ × ℝ^n`, on which the diffeomorphisms of `X` act.

See more: calaque-scheimbauer-infinity-n-cobordisms p.64
See more: calaque-scheimbauer-infinity-n-cobordisms p.70
Convention: a point of Emb(M, ℝ^∞ × box) in Proposition 8.17's proof, not of the space below it, with the vertex of Definition 9.10 under it, for M = X closed, framed, empty to empty, k = (1, …, 1), any box; the embedding is data, as diffeomorphisms of X change it; one into some ℝ^r stands for one into ℝ^∞. -/
structure Marked {n : ℕ} [NeZero n] (X : Manifold.ClosedTangentFramed (𝓡∂ n)) where
  /-- The bordism. -/
  vertex : (((PBordFrGamma n n).obj (1 : ℕ)).obj
    (op fun i : Fin n => loopIndex n (zeroIndex 1) (Fin.castLE (Nat.le_add_left n 1) i))) _⦋0⦌
  /-- The number of coordinates outside those of the bordism. -/
  dim : ℕ
  /-- The identification of `X` with the manifold of the bordism. -/
  embedding : X.carrier → (Fin dim → ℝ) × (Fin n → ℝ)
  /-- The bordism is the closed framed manifold `X`. -/
  isClosedFramedManifold : PBordFrGamma.IsClosedFramedManifold vertex X.carrier X.framing
  /-- The embedding identifies `X`, with its framing, with the manifold of the bordism. -/
  isMarking : PBordFrGamma.IsMarking vertex X.carrier X.framing embedding

/-- The closed framed surface of the marked bordism `m` as a closed 2-morphism of the framed
bordisms, a 2-morphism from the empty bordism to itself: the vertex of `m`, with empty boundary,
as an object of the space of closed 2-cells.

See more: lurie-classification-tft-cobordism-hypothesis p.4
See more: lurie-classification-tft-cobordism-hypothesis p.13
See more: calaque-scheimbauer-infinity-n-cobordisms p.70
Convention: a closed 2-morphism is a cell whose faces are units, an object of the closed cells of the lifted framed bordisms extended by a constant last direction, where field theories take closed surfaces. -/
def surfaceCell {X : Manifold.ClosedTangentFramed (𝓡∂ 2)}
    (m : Marked X) :
    (closedCells 2 (n := 1) (framedBord.{u} 2)).Obj :=
  closedCells.ofCell 2 (n := 1) (framedBord.{u} 2) (zeroIndex 1) (ULift.up m.vertex)
    (hasUnitFaces_two (p := ULift.up m.vertex) m.isClosedFramedManifold)

/-- A loop of closed framed surfaces at the marked bordism `m` of the closed framed surface `X`
that is a mapping loop of the framed mapping class `a`: an edge `path` of the space of closed
2-morphisms of the framed bordisms, from the closed cell of `m` to itself, along which the
embedding of `m` moves to its composite with a framed diffeomorphism in the class `a`.

See more: lurie-classification-tft-cobordism-hypothesis p.20
See more: calaque-scheimbauer-infinity-n-cobordisms p.64
See more: brochier-jordan-snyder-dualizability p.10
Convention: a diffeomorphism is a path in the space of bordisms; here in the space of closed cells, the 2-fold looping at the unit, over a mapping loop in the sense of `HigherBord.PBordFrGamma.IsMappingLoop`, which carries the framings by the homotopy of the framed diffeomorphism. -/
structure SurfaceLoop {X : Manifold.ClosedTangentFramed (𝓡∂ 2)}
    (m : Marked X)
    (a : Manifold.FramedMCG X.isTangentFraming) where
  /-- The path. -/
  path : Δ[1] ⟶ (closedCells 2 (n := 1) (framedBord.{u} 2)).zeroSlice _⦋0⦌
  /-- It starts at the closed cell of `m`. -/
  source : intervalVertex 0 ≫ path =
    SSet.const ((closedCells 2 (n := 1) (framedBord.{u} 2)).objZero (surfaceCell.{u} m))
  /-- It ends there. -/
  target : intervalVertex 1 ≫ path =
    SSet.const ((closedCells 2 (n := 1) (framedBord.{u} 2)).objZero (surfaceCell.{u} m))
  /-- Its family of bordisms is a mapping loop of `a` at the identification of `m`. -/
  isMappingLoop : PBordFrGamma.IsMappingLoop (ULift.down (SSet.yonedaEquiv
      (path ≫ closedCells.toCell 2 (n := 1) (framedBord.{u} 2)
        ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))))) X.carrier X.isTangentFraming m.embedding a

/-- Every framed mapping class has a mapping loop at every marked bordism. -/
theorem nonempty_surfaceLoop {X : Manifold.ClosedTangentFramed (𝓡∂ 2)}
    (m : Marked X)
    (a : Manifold.FramedMCG X.isTangentFraming) : Nonempty (SurfaceLoop.{u} m a) :=
  have ⟨q, h₀, h₁, h⟩ := exists_loop_two.{u} (p := ULift.up m.vertex)
    m.isClosedFramedManifold m.isMarking a
  ⟨⟨q, h₀, h₁, h⟩⟩

/-- The morphisms of the mapping loops at a marked bordism, after a field theory, are the values
of a homomorphism of the framed mapping class group. -/
theorem exists_monoidHom_surfaceLoop {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 3}
    (Z : (symmMonoidalFun (framedBord.{u} 2) A).Obj) {X : Manifold.ClosedTangentFramed (𝓡∂ 2)}
    (m : Marked X) :
    ∃ f : Manifold.FramedMCG X.isTangentFraming →*
        End ((hoCat.map (symmMonoidalFun.closedCellsValue 2 (n := 1) Z)).obj
          (hoCat.mk (surfaceCell.{u} m))),
      ∀ a : Manifold.FramedMCG X.isTangentFraming,
        (hoCat.map (symmMonoidalFun.closedCellsValue 2 (n := 1) Z)).map
          (hoCat.homOfPath (nonempty_surfaceLoop.{u} m a).some.path
            (nonempty_surfaceLoop.{u} m a).some.source
            (nonempty_surfaceLoop.{u} m a).some.target) = f a := by
  obtain ⟨f, hf⟩ := FFT.exists_monoidHom_monodromy_two Z (p := ULift.up m.vertex)
    m.isClosedFramedManifold (hFr := X.isTangentFraming) m.isMarking
  exact ⟨f, fun a => hf a _ _ _ (nonempty_surfaceLoop.{u} m a).some.isMappingLoop⟩

/-- The closed framed 3-manifold of the marked bordism `m` as a closed 3-morphism of the framed
bordisms, a 3-morphism from the empty bordism to itself: the vertex of `m`, with empty boundary,
as an object of the space of closed 3-cells.

See more: lurie-classification-tft-cobordism-hypothesis p.4
See more: lurie-classification-tft-cobordism-hypothesis p.13
See more: calaque-scheimbauer-infinity-n-cobordisms p.70
Convention: a closed 3-morphism is a cell whose faces are units, an object of the closed cells of the lifted framed bordisms extended by a constant last direction, where field theories take closed 3-manifolds. -/
def threeManifoldCell {X : Manifold.ClosedTangentFramed (𝓡∂ 3)}
    (m : Marked X) :
    (closedCells 3 (n := 1) (framedBord.{u} 3)).Obj :=
  closedCells.ofCell 3 (n := 1) (framedBord.{u} 3) (zeroIndex 1) (ULift.up m.vertex)
    (hasUnitFaces_three (p := ULift.up m.vertex) m.isClosedFramedManifold)

/-- A loop of closed framed 3-manifolds at the marked bordism `m` of the closed framed 3-manifold
`X` that is a mapping loop of the framed mapping class `a`: an edge `path` of the space of closed
3-morphisms of the framed bordisms, from the closed cell of `m` to itself, along which the
embedding of `m` moves to its composite with a framed diffeomorphism in the class `a`.

See more: lurie-classification-tft-cobordism-hypothesis p.20
See more: calaque-scheimbauer-infinity-n-cobordisms p.64
See more: brochier-jordan-snyder-dualizability p.10
Convention: a diffeomorphism is a path in the space of bordisms; here in the space of closed cells, the 3-fold looping at the unit, over a mapping loop in the sense of `HigherBord.PBordFrGamma.IsMappingLoop`, which carries the framings by the homotopy of the framed diffeomorphism. -/
structure ThreeManifoldLoop {X : Manifold.ClosedTangentFramed (𝓡∂ 3)}
    (m : Marked X)
    (a : Manifold.FramedMCG X.isTangentFraming) where
  /-- The path. -/
  path : Δ[1] ⟶ (closedCells 3 (n := 1) (framedBord.{u} 3)).zeroSlice _⦋0⦌
  /-- It starts at the closed cell of `m`. -/
  source : intervalVertex 0 ≫ path =
    SSet.const ((closedCells 3 (n := 1) (framedBord.{u} 3)).objZero (threeManifoldCell.{u} m))
  /-- It ends there. -/
  target : intervalVertex 1 ≫ path =
    SSet.const ((closedCells 3 (n := 1) (framedBord.{u} 3)).objZero (threeManifoldCell.{u} m))
  /-- Its family of bordisms is a mapping loop of `a` at the identification of `m`. -/
  isMappingLoop : PBordFrGamma.IsMappingLoop (ULift.down (SSet.yonedaEquiv
      (path ≫ closedCells.toCell 3 (n := 1) (framedBord.{u} 3)
        ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))))) X.carrier X.isTangentFraming m.embedding a

/-- Every framed mapping class has a mapping loop at every marked bordism. -/
theorem nonempty_threeManifoldLoop {X : Manifold.ClosedTangentFramed (𝓡∂ 3)}
    (m : Marked X)
    (a : Manifold.FramedMCG X.isTangentFraming) : Nonempty (ThreeManifoldLoop.{u} m a) :=
  have ⟨q, h₀, h₁, h⟩ := exists_loop_three.{u} (p := ULift.up m.vertex)
    m.isClosedFramedManifold m.isMarking a
  ⟨⟨q, h₀, h₁, h⟩⟩

/-- The morphisms of the mapping loops at a marked bordism, after a field theory, are the values
of a homomorphism of the framed mapping class group. -/
theorem exists_monoidHom_threeManifoldLoop {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
    (Z : (symmMonoidalFun (framedBord.{u} 3) A).Obj) {X : Manifold.ClosedTangentFramed (𝓡∂ 3)}
    (m : Marked X) :
    ∃ f : Manifold.FramedMCG X.isTangentFraming →*
        End ((hoCat.map (symmMonoidalFun.closedCellsValue 3 (n := 1) Z)).obj
          (hoCat.mk (threeManifoldCell.{u} m))),
      ∀ a : Manifold.FramedMCG X.isTangentFraming,
        (hoCat.map (symmMonoidalFun.closedCellsValue 3 (n := 1) Z)).map
          (hoCat.homOfPath (nonempty_threeManifoldLoop.{u} m a).some.path
            (nonempty_threeManifoldLoop.{u} m a).some.source
            (nonempty_threeManifoldLoop.{u} m a).some.target) = f a := by
  obtain ⟨f, hf⟩ := FFT.exists_monoidHom_monodromy_three Z (p := ULift.up m.vertex)
    m.isClosedFramedManifold (hFr := X.isTangentFraming) m.isMarking
  exact ⟨f, fun a => hf a _ _ _ (nonempty_threeManifoldLoop.{u} m a).some.isMappingLoop⟩

end FramedBordism

section DimTwo

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 3} {P : TensPresentation k A}
  {e : (A.obj (0 : ℕ)).Obj} {X : Manifold.ClosedTangentFramed (𝓡∂ 2)}

/-- The vector space `Z(X)` of a closed framed surface `X`, embedded as the bordism `m`, under a
framed 2-dimensional field theory `Z` with values in `Tens` given as a model `A` with a presentation
`P` strict at the unit `e`: the value at `k` of the endofunctor of the category of vector spaces
that is the value of `Z` at `X`.

See more: brochier-jordan-snyder-dualizability p.10
Convention: `Z(X)` is the value at `k` of the endofunctor of vector spaces that `Z` assigns to the bordism of `X` through a presentation strict at the unit, as the source chooses no model; the space depends on the embedding only up to isomorphism. -/
def TensPresentation.stateSpace (hP : P.IsStrictAtUnit e)
    (Z : (symmMonoidalFun (framedBord.{u} 2) A).Obj)
    (m : FramedBordism.Marked X) :
    ModuleCat.{u} k :=
  (TensPresentation.evalAtField).obj ((TensPresentation.valueEndofunctor hP Z).obj
    (hoCat.mk (FramedBordism.surfaceCell.{u} m)))

/-- The linear endomorphism of `Z(X)` given by a loop `l` of closed framed surfaces at the bordism
`m`: the morphism of the path in the homotopy category of closed 2-morphisms, carried along
the field theory and read on vector spaces.

See more: brochier-jordan-snyder-dualizability p.10
See more: lurie-classification-tft-cobordism-hypothesis p.20
Convention: a path gives the class of its degenerate arrow in the homotopy category, so a path followed by another acts by the first and then the second; the morphism is read on vector spaces by the functor that defines `Z(X)`. -/
def TensPresentation.monodromy (hP : P.IsStrictAtUnit e)
    (Z : (symmMonoidalFun (framedBord.{u} 2) A).Obj)
    {m : FramedBordism.Marked X}
    {a : Manifold.FramedMCG X.isTangentFraming} (l : FramedBordism.SurfaceLoop.{u} m a) :
    Module.End k (TensPresentation.stateSpace hP Z m) :=
  (TensPresentation.evalAtField.map ((TensPresentation.valueEndofunctor hP Z).map
    (hoCat.homOfPath l.path l.source l.target))).hom

/-- The monodromy of the chosen loop of the trivial class is the identity. -/
theorem TensPresentation.monodromy_some_one (hP : P.IsStrictAtUnit e)
    (Z : (symmMonoidalFun (framedBord.{u} 2) A).Obj)
    (m : FramedBordism.Marked X) :
    TensPresentation.monodromy hP Z
      (FramedBordism.nonempty_surfaceLoop.{u} m 1).some = 1 := by
  obtain ⟨f, hf⟩ := FramedBordism.exists_monoidHom_surfaceLoop Z m
  unfold TensPresentation.monodromy TensPresentation.valueEndofunctor readValue
  rw [Functor.comp_map, hf, map_one, End.one_def, CategoryTheory.Functor.map_id]
  exact congrArg ModuleCat.Hom.hom (TensPresentation.evalAtField.map_id _)

/-- The monodromy of the chosen loops is multiplicative. -/
theorem TensPresentation.monodromy_some_mul (hP : P.IsStrictAtUnit e)
    (Z : (symmMonoidalFun (framedBord.{u} 2) A).Obj)
    (m : FramedBordism.Marked X)
    (a b : Manifold.FramedMCG X.isTangentFraming) :
    TensPresentation.monodromy hP Z
        (FramedBordism.nonempty_surfaceLoop.{u} m (a * b)).some =
      TensPresentation.monodromy hP Z (FramedBordism.nonempty_surfaceLoop.{u} m a).some *
        TensPresentation.monodromy hP Z
          (FramedBordism.nonempty_surfaceLoop.{u} m b).some := by
  obtain ⟨f, hf⟩ := FramedBordism.exists_monoidHom_surfaceLoop Z m
  unfold TensPresentation.monodromy TensPresentation.valueEndofunctor readValue
  rw [Functor.comp_map, Functor.comp_map, Functor.comp_map, hf, hf, hf, map_mul, End.mul_def,
    CategoryTheory.Functor.map_comp]
  exact congrArg ModuleCat.Hom.hom (TensPresentation.evalAtField.map_comp _ _)

/-- The action of the framed mapping class group of the closed framed surface `X` on its vector
space `Z(X)`, for the embedding of `m`: a class acts by the monodromy of a mapping loop of it at
`m`. This is a linear representation, and all mapping loops of a class at `m` have the same
monodromy.

See more: brochier-jordan-snyder-dualizability p.10
See more: lurie-classification-tft-cobordism-hypothesis p.20
Convention: the group is π₀ of the framed diffeomorphisms; a class acts by the monodromy of one chosen mapping loop, any other giving the same; the action is covariant, the class of `f` going by the path of embeddings from `j` to `j ∘ f`. -/
def TensPresentation.mappingClassAction
    (hP : P.IsStrictAtUnit e)
    (Z : (symmMonoidalFun (framedBord.{u} 2) A).Obj)
    (m : FramedBordism.Marked X) :
    Representation k (Manifold.FramedMCG X.isTangentFraming)
      (TensPresentation.stateSpace hP Z m) :=
  representationOfMap
    (fun a => TensPresentation.monodromy hP Z (FramedBordism.nonempty_surfaceLoop.{u} m a).some)
    (TensPresentation.monodromy_some_one hP Z m) (TensPresentation.monodromy_some_mul hP Z m)

end DimTwo

section DimThree

variable {S : SubBrTens k} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
  {P : BrTensPresentation S A} {e : (A.obj (0 : ℕ)).Obj}
  {X : Manifold.ClosedTangentFramed (𝓡∂ 3)}

/-- The vector space `Z(X)` of a closed framed 3-manifold `X`, embedded as the bordism `m`, under
a framed 3-dimensional field theory `Z` with values in `BrTens`, or in its sub-4-category `S`,
given as a model `A` with a presentation `P` strict up to dimension 2 at the unit `e`: the value
at `k` of the endofunctor of the category of vector spaces that is the value of `Z` at `X`.

See more: brochier-jordan-snyder-dualizability p.10
Convention: `Z(X)` is the value at `k` of the endofunctor of vector spaces that `Z` assigns to the bordism of `X` through a presentation strict at the unit, as the source chooses no model; the space depends on the embedding only up to isomorphism. -/
def BrTensPresentation.stateSpace (hP : BrTensPresentation.IsStrictAtUnitTwo P e)
    (Z : (symmMonoidalFun (framedBord.{u} 3) A).Obj)
    (m : FramedBordism.Marked X) :
    ModuleCat.{u} k :=
  (BrTensPresentation.evalAtField).obj ((BrTensPresentation.valueEndofunctor hP Z).obj
    (hoCat.mk (FramedBordism.threeManifoldCell.{u} m)))

/-- The linear endomorphism of `Z(X)` given by a loop `l` of closed framed 3-manifolds at the
bordism `m`: the morphism of the path in the homotopy category of closed 3-morphisms, carried along
the field theory and read on vector spaces.

See more: brochier-jordan-snyder-dualizability p.10
See more: lurie-classification-tft-cobordism-hypothesis p.20
Convention: a path gives the class of its degenerate arrow in the homotopy category, so a path followed by another acts by the first and then the second; the morphism is read on vector spaces by the functor that defines `Z(X)`. -/
def BrTensPresentation.monodromy (hP : BrTensPresentation.IsStrictAtUnitTwo P e)
    (Z : (symmMonoidalFun (framedBord.{u} 3) A).Obj)
    {m : FramedBordism.Marked X}
    {a : Manifold.FramedMCG X.isTangentFraming} (l : FramedBordism.ThreeManifoldLoop.{u} m a) :
    Module.End k (BrTensPresentation.stateSpace hP Z m) :=
  (BrTensPresentation.evalAtField.map ((BrTensPresentation.valueEndofunctor hP Z).map
    (hoCat.homOfPath l.path l.source l.target))).hom

/-- The monodromy of the chosen loop of the trivial class is the identity. -/
theorem BrTensPresentation.monodromy_some_one (hP : BrTensPresentation.IsStrictAtUnitTwo P e)
    (Z : (symmMonoidalFun (framedBord.{u} 3) A).Obj)
    (m : FramedBordism.Marked X) :
    BrTensPresentation.monodromy hP Z
      (FramedBordism.nonempty_threeManifoldLoop.{u} m 1).some = 1 := by
  obtain ⟨f, hf⟩ := FramedBordism.exists_monoidHom_threeManifoldLoop Z m
  unfold BrTensPresentation.monodromy BrTensPresentation.valueEndofunctor readValue
  rw [Functor.comp_map, hf, map_one, End.one_def, CategoryTheory.Functor.map_id]
  exact congrArg ModuleCat.Hom.hom (BrTensPresentation.evalAtField.map_id _)

/-- The monodromy of the chosen loops is multiplicative. -/
theorem BrTensPresentation.monodromy_some_mul (hP : BrTensPresentation.IsStrictAtUnitTwo P e)
    (Z : (symmMonoidalFun (framedBord.{u} 3) A).Obj)
    (m : FramedBordism.Marked X)
    (a b : Manifold.FramedMCG X.isTangentFraming) :
    BrTensPresentation.monodromy hP Z
        (FramedBordism.nonempty_threeManifoldLoop.{u} m (a * b)).some =
      BrTensPresentation.monodromy hP Z (FramedBordism.nonempty_threeManifoldLoop.{u} m a).some *
        BrTensPresentation.monodromy hP Z
          (FramedBordism.nonempty_threeManifoldLoop.{u} m b).some := by
  obtain ⟨f, hf⟩ := FramedBordism.exists_monoidHom_threeManifoldLoop Z m
  unfold BrTensPresentation.monodromy BrTensPresentation.valueEndofunctor readValue
  rw [Functor.comp_map, Functor.comp_map, Functor.comp_map, hf, hf, hf, map_mul, End.mul_def,
    CategoryTheory.Functor.map_comp]
  exact congrArg ModuleCat.Hom.hom (BrTensPresentation.evalAtField.map_comp _ _)

/-- The action of the framed mapping class group of the closed framed 3-manifold `X` on its vector
space `Z(X)`, for the embedding of `m`: a class acts by the monodromy of a mapping loop of it at
`m`. This is a linear representation, and all mapping loops of a class at `m` have the same
monodromy.

See more: brochier-jordan-snyder-dualizability p.10
See more: lurie-classification-tft-cobordism-hypothesis p.20
Convention: the group is π₀ of the framed diffeomorphisms; a class acts by the monodromy of one chosen mapping loop, any other giving the same; the action is covariant, the class of `f` going by the path of embeddings from `j` to `j ∘ f`. -/
def BrTensPresentation.mappingClassAction
    (hP : BrTensPresentation.IsStrictAtUnitTwo P e)
    (Z : (symmMonoidalFun (framedBord.{u} 3) A).Obj)
    (m : FramedBordism.Marked X) :
    Representation k (Manifold.FramedMCG X.isTangentFraming)
      (BrTensPresentation.stateSpace hP Z m) :=
  representationOfMap
    (fun a => BrTensPresentation.monodromy hP Z
      (FramedBordism.nonempty_threeManifoldLoop.{u} m a).some)
    (BrTensPresentation.monodromy_some_one hP Z m) (BrTensPresentation.monodromy_some_mul hP Z m)

end DimThree

end PrTensor
