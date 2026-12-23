import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Points.StringPoint
import Canon.PrTensor.Presentation.Proofs.GridPoints.PlaceFunctor

/-!
# The points of diagrams at the places of grids

A map from the chains of places of grids to a row of a family of rows gives a point of the
`Γ`-object of all maps into the powers of the rows, with two directions of algebras.  The point is
natural: restriction of the places gives the image of the point.  A diagram of chains of 2-cells of
a bicategory at the places of grids is such a map.

## Main definitions and results

* `BraidedDualizability.BrTensModel.pointOfPlaces`: the point of a map.
* `BraidedDualizability.BrTensModel.map_pointOfPlaces`: naturality.
* `BraidedDualizability.BrTensModel.gridPoint`: the point of a diagram.
* `BraidedDualizability.BrTensModel.family_gridPoint`: its family of algebras.
* `BraidedDualizability.BrTensModel.map_gridPoint`: naturality.
-/

universe u v v' w

noncomputable section

open CategoryTheory MonoidalCategory Opposite Simplicial SSet InfinityCat
open HigherCat (rowsAmbient takeFunctor dropFunctor initFunctor)
open CartesianMonoidalCategory (fst snd lift)
open ComparisonTheorems.TCPresentation ComparisonTheorems.TCPresentation.StrongArrows

namespace BraidedDualizability.BrTensModel

open TensModel

/-- The boxes at a place. -/
@[simps]
def GridPlace.boxFunctor (m a b : ℕ) : GridPlace.{u} m a b ⥤ FinPtd.{u} where
  obj p := FinPtd.of p.size
  map u := u.boxMap

/-- The chains of places of the simplices of families of algebras. -/
def placeMap (A : FinPtd.{u}) (I : Fin 2 → SimplexCategory) (b : SimplexCategory) :
    stdSimplex.{u}.obj b ⊗ (nerve (Under A) ⊗ NDelta.over.{u} I) ⟶
      nerve (Fin (b.len + 1) × GridPlace.{u} A.card (I 0).len (I 1).len) where
  app _ := ↾fun x => Functor.prod' (stdSimplex.objEquiv x.1).toOrderHom.monotone.functor
    (Functor.prod' x.2.1 x.2.2 ⋙ placeFunctor A I)
  naturality _ _ _ := rfl

/-- Places with the same data. -/
theorem GridPlace.hom_heq {m a b : ℕ} {p p' q q' : GridPlace.{u} m a b} (hp : p = p') (hq : q = q')
    {u : p ⟶ q} {u' : p' ⟶ q'} (h₁ : u.colourMap ≍ u'.colourMap) (h₂ : u.row ≍ u'.row)
    (h₃ : u.col ≍ u'.col) (h₄ : u.boxMap ≍ u'.boxMap) : u ≍ u' := by
  subst hp hq
  exact heq_of_eq (GridPlace.Hom.ext (eq_of_heq h₁) (eq_of_heq h₂) (eq_of_heq h₃) (eq_of_heq h₄))

variable {A A' : FinPtd.{u}} {I I' : Fin 2 → SimplexCategory} {b b' : SimplexCategory}

/-- The places of the restriction along maps of pointed sets and of ordinals. -/
theorem base_gridPlace (α : A ⟶ A') (θ : I' ⟶ I) (x : Under A' × (Over (DeltaN.of.{u} I'))ᵒᵖ) :
    (GridPlace.base (pointedColour α) (θ 0).toOrderHom (θ 1).toOrderHom).obj (gridPlace x) =
      gridPlace (((Under.map α).prod (Over.map ((DeltaN.lift 2).map θ)).op).obj x) :=
  congrArg (fun φ => (⟨_, _, _, _, φ, _, _, _⟩ : GridPlace.{u} A.card (I 0).len (I 1).len))
    (pointedColour_comp α x.1.hom).symm

/-- The functors to places are compatible with restriction. -/
theorem placeFunctor_comp_base (α : A ⟶ A') (θ : I' ⟶ I) :
    placeFunctor A' I' ⋙
        GridPlace.base (pointedColour α) (θ 0).toOrderHom (θ 1).toOrderHom =
      (Under.map α).prod (Over.map ((DeltaN.lift 2).map θ)).op ⋙ placeFunctor A I :=
  CategoryTheory.Functor.hext (base_gridPlace α θ) fun x y _ =>
    GridPlace.hom_heq (base_gridPlace α θ x) (base_gridPlace α θ y) HEq.rfl HEq.rfl HEq.rfl HEq.rfl

/-- The chains of places of a restriction. -/
theorem placeMap_natural (α : A ⟶ A') (θ : I' ⟶ I) (g : b' ⟶ b) :
    placeMap A' I' b' ≫ nerveMap (g.toOrderHom.monotone.functor.prod
        (GridPlace.base (pointedColour α) (θ 0).toOrderHom (θ 1).toOrderHom)) =
      (stdSimplex.{u}.map g ⊗ₘ (nerveMap (Under.map α) ⊗ₘ (NDelta.overFunctor.{u} 2).map θ)) ≫
        placeMap A I b := by
  ext ⟨n⟩ x
  exact congrArg (fun F => Functor.prod' ((stdSimplex.objEquiv x.1).toOrderHom.monotone.functor ⋙
    g.toOrderHom.monotone.functor) (Functor.prod' x.2.1 x.2.2 ⋙ F)) (placeFunctor_comp_base α θ)

section Point

variable {𝒱 : (Fin 1 → SimplexCategory)ᵒᵖ ⥤ SSet.{u}} {m m' : ℕ}
  {K K' : Fin (2 + 1 + 1) → SimplexCategory}

/-- The point of the ambient space that a map from the chains of places of grids gives. -/
def pointOfPlaces (H : nerve (Fin ((K 2).len + 1) × GridPlace.{u} m (K 0).len (K 1).len) ⟶
      𝒱.obj (op ((dropFunctor (2 + 1) 1).obj K))) :
    (((rowsAmbient 𝒱 2).obj m).obj (op K)) _⦋0⦌ :=
  ambientPoint (placeMap (FinPtd.ofGamma.obj m)
    ((initFunctor 2).obj ((takeFunctor (2 + 1) 1).obj K)) (K 2) ≫ H)

variable (H : nerve (Fin ((K 2).len + 1) × GridPlace.{u} m (K 0).len (K 1).len) ⟶
  𝒱.obj (op ((dropFunctor (2 + 1) 1).obj K)))

/-- The family of algebras of the point. -/
theorem family_pointOfPlaces : family (chainMap (pointOfPlaces H)) =
    MonoidalClosed.curry (placeMap (FinPtd.ofGamma.obj m)
      ((initFunctor 2).obj ((takeFunctor (2 + 1) 1).obj K)) (K 2) ≫ H) :=
  family_chainMap_ambientPoint _

/-- The family of algebras of the point of a map over the boxes is constant over the pointed finite
sets. -/
theorem family_pointOfPlaces_comp {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}}
    (hH : H ≫ π.app _ = nerveMap (CategoryTheory.Prod.snd _ _ ⋙ GridPlace.boxFunctor m _ _)) :
    family (chainMap (pointOfPlaces H)) ≫ (ihom _).map (π.app _) =
      (_ ◁ NDelta.overProj.{u} _ ≫ gammaBase.{u} 2 m) ≫ MonoidalClosed.curry (snd _ _) := by
  rw [family_pointOfPlaces]
  refine (MonoidalClosed.curry_natural_right _ _).symm.trans
    (Eq.trans (congrArg MonoidalClosed.curry ?_) (MonoidalClosed.curry_natural_left _ _))
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hH).trans ?_)
  refine Eq.trans ?_ (CartesianMonoidalCategory.whiskerLeft_snd _ _).symm
  rfl

/-- The restriction of the places of grids along maps of the pointed set and of the multi-index. -/
abbrev restrictPlaces (f : @Quiver.Hom HigherCat.SegalGamma _ m m') (g : K' ⟶ K) :
    Fin ((K' 2).len + 1) × GridPlace.{u} m' (K' 0).len (K' 1).len ⥤
      Fin ((K 2).len + 1) × GridPlace.{u} m (K 0).len (K 1).len :=
  (g 2).toOrderHom.monotone.functor.prod (GridPlace.base
    (pointedColour (FinPtd.ofGamma.{u}.map f)) (g 0).toOrderHom (g 1).toOrderHom)

/-- **The point of a map from the places of grids is natural.** -/
theorem map_pointOfPlaces (f : @Quiver.Hom HigherCat.SegalGamma _ m m') (g : K' ⟶ K) :
    (((rowsAmbient 𝒱 2).map f).app (op K')).app _
      ((((rowsAmbient 𝒱 2).obj m).map g.op).app _ (pointOfPlaces H)) =
        pointOfPlaces (𝒱 := 𝒱) (nerveMap (restrictPlaces f g) ≫ H ≫
          𝒱.map ((dropFunctor (2 + 1) 1).map g).op) := by
  rw [pointOfPlaces, map_ambientPoint, gammaMap_ambientPoint, pointOfPlaces]
  refine congrArg ambientPoint ?_
  have h := placeMap_natural (FinPtd.ofGamma.{u}.map f)
    ((initFunctor 2).map ((takeFunctor (2 + 1) 1).map g)) (g 2)
  refine Eq.trans ?_ ((congrArg (· ≫ _) h.symm).trans (Category.assoc _ _ _))
  exact ComparisonTheorems.TCPresentation.Points.tensorHom_comp_comp _ _ _ _ _ _

end Point

section Diagram

open Published2.DuskinNerve

variable {B : Type v} [Bicategory.{w, v'} B] {m m' : ℕ} {K K' : Fin (2 + 1 + 1) → SimplexCategory}
  (D : Diagram (nerve (Fin ((K 2).len + 1) × GridPlace.{max v w v'} m (K 0).len (K 1).len))
    (Chains B (K 3)))

/-- The point of the ambient space that a diagram of chains of 2-cells at the places of grids
gives. -/
def gridPoint : (((rowsAmbient (rows B) 2).obj m).obj (op K)) _⦋0⦌ :=
  pointOfPlaces (𝒱 := rows B) D.toHom

/-- The family of algebras of the point. -/
theorem family_gridPoint : family (chainMap (gridPoint D)) =
    MonoidalClosed.curry (placeMap (FinPtd.ofGamma.obj m)
      ((initFunctor 2).obj ((takeFunctor (2 + 1) 1).obj K)) (K 2) ≫ D.toHom) :=
  family_pointOfPlaces (𝒱 := rows B) D.toHom

/-- The family of algebras of the point of a diagram over the boxes is constant over the pointed
finite sets. -/
theorem family_gridPoint_comp (P : Pseudofunctor B (LocallyDiscrete FinPtd.{max v w v'}))
    (hD : D.toHom ≫ (rowsProj P).app (op ((dropFunctor (2 + 1) 1).obj K)) =
      nerveMap (CategoryTheory.Prod.snd _ _ ⋙ GridPlace.boxFunctor m _ _)) :
    family (chainMap (gridPoint D)) ≫ (ihom _).map ((rowsProj P).app _) =
      (_ ◁ NDelta.overProj.{max v w v'} _ ≫ gammaBase.{max v w v'} 2 m) ≫
        MonoidalClosed.curry (snd _ _) :=
  family_pointOfPlaces_comp (𝒱 := rows B) D.toHom (π := rowsProj P) hD

/-- The restriction of a diagram along maps of the pointed set and of the multi-index. -/
def restrictDiagram (f : @Quiver.Hom HigherCat.SegalGamma _ m m') (g : K' ⟶ K) :
    Diagram (nerve (Fin ((K' 2).len + 1) × GridPlace.{max v w v'} m' (K' 0).len (K' 1).len))
      (Chains B (K' 3)) :=
  Chains.reindex (g 3) (D.comap (nerveMap (restrictPlaces f g)))

/-- **The point of a diagram at the places of grids is natural.** -/
theorem map_gridPoint (f : @Quiver.Hom HigherCat.SegalGamma _ m m') (g : K' ⟶ K) :
    (((rowsAmbient (rows B) 2).map f).app (op K')).app _
      ((((rowsAmbient (rows B) 2).obj m).map g.op).app _ (gridPoint D)) =
        gridPoint (restrictDiagram D f g) := by
  refine (map_pointOfPlaces (𝒱 := rows B) D.toHom f g).trans
    (congrArg (pointOfPlaces (𝒱 := rows B)) ?_)
  exact (Category.assoc _ _ _).symm.trans (congrArg
    (· ≫ (rows B).map ((dropFunctor (2 + 1) 1).map g).op) (toHom_comap _ D).symm)

end Diagram

end BraidedDualizability.BrTensModel
