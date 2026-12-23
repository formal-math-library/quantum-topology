import Canon.CobordismLow.DimensionTwo.Proofs.Assembly.CapPairs
import Canon.CobordismGeneral.Values.Proofs.Cap.Transport
import Canon.HigherCat.Pointed
import Canon.CobordismLow.DimensionTwo.Proofs.Generation.PairCorner
import Canon.TangleGeneral.Values.Proofs.Plane
import Canon.TangleGeneral.Values.Proofs.Shape

/-!
# Based caps

A cap is based when its bottom, its two outer sides and the three vertices on its top are the
constant ones at a base object.  When universal caps are determined by their sides with one short
edge, and exist over all of these, the based universal caps are equivalent to the based short
edges.  For tangles these are the endomorphisms of the base in the dimension of the point.

## Main definitions

* `TangleGeneral.Values.cornerRight`, `cornerBase`: the sides with the right short edge, and the
  sides without short edges.
* `TangleGeneral.Values.constVertex`: the constant map out of a shape at an object.
* `TangleGeneral.Values.basedMaps`, `basedCaps`, `basedCapSide`: based maps, based caps of chosen
  components and their restriction to sides.

## Main results

* `TangleGeneral.Values.isWeakEquivalence_pullback_map_of_componentsImage`
* `TangleGeneral.Values.isWeakEquivalence_basedCapSide`: **based caps are their based sides.**
-/

open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra SSet.modelCategoryQuillen
open CobordismGeneral.Values (componentsImage)
open Canon (mapSpace componentsSubcomplex componentsLift)

noncomputable section

namespace TangleGeneral.Values

/-- Chosen components which are their image along a fibration, and hit the whole of a subspace
there, are that subspace after base change. -/
theorem isWeakEquivalence_pullback_map_of_componentsImage {X B A T : SSet.{0}} [SSet.KanComplex B]
    (P : X ⟶ B) [Fibration P] (Q : B ⟶ A) (a : T ⟶ A) (S : Set (SSet.π₀ X))
    (hS : Canon.IsWeakEquivalence (componentsImage P S))
    (hex : ∀ z : (pullback Q a : SSet.{0}) _⦋0⦌,
      SSet.π₀.mk ((pullback.fst Q a).app (op ⦋0⦌) z) ∈ SSet.mapπ₀ P '' S) :
    Canon.IsWeakEquivalence (pullback.map ((componentsSubcomplex X S).ι ≫ P ≫ Q) a Q a
      ((componentsSubcomplex X S).ι ≫ P) (𝟙 T) (𝟙 A) (by simp) (by simp)) := by
  have := Canon.fibration_componentsSubcomplex_ι X S
  let q := (componentsSubcomplex X S).ι ≫ P
  have hf : Canon.IsWeakEquivalence (pullback.fst (pullback.fst Q a) q) :=
    CobordismLow.Local.isWeakEquivalence_pullback_fst_of_componentsLift (pullback.fst Q a) q hex
      (CobordismGeneral.Values.π₀_mk_mem_image P S) hS
  have hcomm : (componentsSubcomplex X S).ι ≫ P ≫ Q = q ≫ Q := (Category.assoc _ _ _).symm
  let m : pullback ((componentsSubcomplex X S).ι ≫ P ≫ Q) a ⟶ pullback Q a :=
    pullback.map _ _ _ _ q (𝟙 T) (𝟙 A) (by simp [q]) (by simp)
  have sq : IsPullback m (pullback.fst _ _) (pullback.fst Q a) q := by
    refine IsPullback.of_right ?_ (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback Q a).flip
    rw [pullback.lift_snd, Category.comp_id, ← hcomm]
    exact (IsPullback.of_hasPullback _ a).flip
  change Canon.IsWeakEquivalence m
  rw [show m = sq.isoPullback.hom ≫ pullback.fst _ _ from (sq.isoPullback_hom_fst).symm]
  exact (Canon.IsWeakEquivalence.of_isIso _).comp hf

/-- The sides without the left short edge. -/
def cornerRight : LowerSet (CobordismLow.Local.Face 1 CobordismLow.Local.pairIndex) :=
  CobordismLow.Local.cornerSides ⊓ CobordismLow.Local.avoiding
    (k := CobordismLow.Local.pairIndex) ({1, 2} : Finset (Fin 4)) ({1} : Finset (Fin 3))

/-- The sides without short edges: the bottom, the outer sides and the vertices on the top. -/
def cornerBase : LowerSet (CobordismLow.Local.Face 1 CobordismLow.Local.pairIndex) :=
  CobordismLow.Local.cornerLeft ⊓ cornerRight

/-- The base is part of the sides with the left short edge. -/
theorem cornerBase_le_left : cornerBase ≤ CobordismLow.Local.cornerLeft :=
  inf_le_left

/-- The base is part of the sides with the right short edge. -/
theorem cornerBase_le_right : cornerBase ≤ cornerRight :=
  inf_le_right

/-- The left sides are part of the corner. -/
theorem cornerLeft_le_pairCorner : CobordismLow.Local.cornerLeft ≤ CobordismLow.Local.pairCorner :=
  CobordismLow.Local.cornerLeft_le.trans
    (CobordismLow.Local.cornerSides_le.trans CobordismLow.Local.cornerBoundary_le)

/-- The right sides are part of the corner. -/
theorem cornerRight_le_pairCorner : cornerRight ≤ CobordismLow.Local.pairCorner :=
  inf_le_left.trans
    (CobordismLow.Local.cornerSides_le.trans CobordismLow.Local.cornerBoundary_le)

variable {N : ℕ} {K : Fin N → SimplexCategory}

/-- The constant map out of a diagram at an object, as a point of the space of maps. -/
def constVertex (A : Local.Diagram N) {Y : Local.Diagram N}
    (y : HigherCat.NUpleSimplicialSpace.Obj Y) :
    (mapSpace A Y) _⦋0⦌ :=
  mapSpace.ofHom (HigherCat.NUpleSimplicialSpace.constAt A y)

/-- Maps out of a shape which are constant at an object on a smaller one. -/
abbrev basedMaps {b s : Faces K} (h : b ≤ s) (Y : Local.Diagram N)
    (y : HigherCat.NUpleSimplicialSpace.Obj Y) : SSet.{0} :=
  pullback (mapSpace.precomp (shapeMap h) Y)
    (SSet.const (constVertex (shape b).toDiagram y) : Δ[0] ⟶ _)

variable {b s t : Faces K} (Y : Local.Diagram N) (y : HigherCat.NUpleSimplicialSpace.Obj Y)

/-- Based maps in chosen components: the based caps, for the classes of universal caps. -/
abbrev basedCaps (hbs : b ≤ s) (hst : s ≤ t) (S : Set (SSet.π₀ (mapSpace (shape t).toDiagram Y))) :
    SSet.{0} :=
  pullback ((componentsSubcomplex _ S).ι ≫ mapSpace.precomp (shapeMap hst) Y ≫
    mapSpace.precomp (shapeMap hbs) Y)
    (SSet.const (constVertex (shape b).toDiagram y) : Δ[0] ⟶ _)

/-- The restriction of based caps to based sides. -/
abbrev basedCapSide (hbs : b ≤ s) (hst : s ≤ t)
    (S : Set (SSet.π₀ (mapSpace (shape t).toDiagram Y))) :
    basedCaps Y y hbs hst S ⟶ basedMaps hbs Y y :=
  pullback.map _ _ _ _ ((componentsSubcomplex _ S).ι ≫ mapSpace.precomp (shapeMap hst) Y) (𝟙 _)
    (𝟙 _) (by simp) (by simp)

variable {Y y}

/-- **Based caps are their based sides**, when the chosen caps are determined by these sides and
exist over every based one. -/
theorem isWeakEquivalence_basedCapSide (hY : Canon.IsInjectivelyFibrant Y) (hbs : b ≤ s)
    (hst : s ≤ t) (S : Set (SSet.π₀ (mapSpace (shape t).toDiagram Y)))
    (hS : Canon.IsWeakEquivalence (componentsImage (mapSpace.precomp (shapeMap hst) Y) S))
    (hex : ∀ o : (mapSpace (shape s).toDiagram Y) _⦋0⦌,
      (mapSpace.precomp (shapeMap hbs) Y).app (op ⦋0⦌) o = constVertex (shape b).toDiagram y →
        SSet.π₀.mk o ∈ SSet.mapπ₀ (mapSpace.precomp (shapeMap hst) Y) '' S) :
    Canon.IsWeakEquivalence (basedCapSide Y y hbs hst S) := by
  have := Canon.mapSpace.kanComplex hY (X := (shape s).toDiagram)
  have := Canon.mapSpace.fibration_precomp (shapeMap hst) hY
  refine isWeakEquivalence_pullback_map_of_componentsImage _ _ _ S hS fun z ↦ hex _ ?_
  exact (NatTrans.comp_app_apply _ _ _ _).symm.trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition (f := mapSpace.precomp
      (shapeMap hbs) Y) (g := SSet.const (constVertex (shape b).toDiagram y))) (op ⦋0⦌)) z)

end TangleGeneral.Values
