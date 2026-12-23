import Canon.Bridge.Proofs.HigherCat.Cells.Triangle
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.ArrowSquares
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.ArrowMaps

/-!
# Strict morphisms, their faces and their arrows

Strict morphisms between two objects go along a map to strict morphisms between named images and,
along a square, their arrows go to the arrows of their faces. Under a map that is injective in
every degree a strict morphism between images, of the first three depths, lifts as soon as its
cell does; so morphisms between strict triangles are found from their faces.

## Main results

* `BraidedDualizability.BrTensModel.strictFace`, `strictSquare`: faces and squares.
* `BraidedDualizability.BrTensModel.MapsObj`, `homToMapOfEq`: named images, and the map from strict
  morphisms to the arrows between them.
* `BraidedDualizability.BrTensModel.exists_strictHom`, `exists_strictHom₂`, `exists_strictHom₃`:
  lifts along injective maps.
-/

universe v

noncomputable section

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace
open Canon.MultiSimplicialSpace (Hom mapHom mapCell₁ mapCell₂ mapCell₃ sliceMap homι cell cell₃
  Simplices)
open TensorCat.TCPresentation (homSpaceArrow)

namespace BraidedDualizability.BrTensModel

section Faces

variable {n : ℕ} {T A : NUpleSimplicialSpace.{v} (n + 1)} (α : T ⟶ A) {s t : T.Obj} {a b : A.Obj}

/-- The strict morphisms between two objects, sent to those between named images. -/
def strictFace (ha : objMap α s = a) (hb : objMap α t = b) : Hom s t ⟶ Hom a b :=
  HigherCat.liftHom (homι s t ≫ sliceMap α (op ⦋1⦌)) a b fun k m σ => by
    subst ha hb
    exact (((mapHom α s t).app k).app m σ).2

/-- The image of a strict morphism is known by its cell. -/
theorem objMap_strictFace (ha : objMap α s = a) (hb : objMap α t = b) (v : (Hom s t).Object)
    (F : (Hom a b).Object) (h : mapCell₁ α v.1 = F.1) : objMap (strictFace α ha hb) v = F :=
  Subtype.ext h

/-- The face of a strict morphism, between the images themselves, is its image. -/
theorem strictFace_rfl (s t : T.Obj) :
    strictFace α (s := s) (t := t) rfl rfl = mapHom α s t :=
  rfl

/-- Arrows of strict morphisms go to the arrows of their faces. -/
theorem homTo_comp_homSpaceMapOfEq (ha : objMap α s = a) (hb : objMap α t = b) :
    homTo T s t ≫ homSpaceMapOfEq α ha hb = strictFace α ha hb ≫ homTo A a b := by
  subst ha hb
  rw [homSpaceMapOfEq_rfl, strictFace_rfl]
  exact (mapHom_comp_homTo α s t).symm

/-- An arrow of a strict morphism goes to the arrow of its face. -/
theorem objMap_homSpaceMapOfEq_homTo (ha : objMap α s = a) (hb : objMap α t = b)
    (v : (Hom s t).Object) (F : (Hom a b).Object) (h : mapCell₁ α v.1 = F.1) :
    objMap (homSpaceMapOfEq α ha hb) (objMap (homTo T s t) v) = objMap (homTo A a b) F :=
  (congrArg (fun φ => objMap φ v) (homTo_comp_homSpaceMapOfEq α ha hb)).trans
    (congrArg (objMap (homTo A a b)) (objMap_strictFace α ha hb v F h))

variable {P W : NUpleSimplicialSpace.{v} (n + 1)} {p : T ⟶ P} {π : P ⟶ W} {ψ : A ⟶ W} {α}

/-- Over a square the strict morphisms between two objects of the corner give a square of spaces
of all arrows, through the strict morphisms between their images. -/
theorem strictSquare (e : p ≫ π = α ≫ ψ) (ha : objMap α s = a) (hb : objMap α t = b) :
    (homToMap p s t ≫ homSpaceArrow P (objMap p s) (objMap p t)) ≫ (curryMap π).app (op ⦋1⦌) =
      strictFace α ha hb ≫ homToMap ψ a b ≫ homSpaceArrow W (objMap ψ a) (objMap ψ b) := by
  refine Eq.trans (Eq.trans ?_ (congrArg (homTo T s t ≫ ·) (arrowsMap_square e ha hb))) ?_
  · refine (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans ?_)
    refine congrArg (homTo T s t ≫ ·) (((Category.assoc _ _ _).symm.trans ?_))
    exact congrArg (· ≫ (curryMap π).app (op ⦋1⦌))
      ((congrArg (· ≫ homSpaceArrow P _ _) (homSpaceMapOfEq_rfl p s t).symm).trans
        (homSpaceMapOfEq_homSpaceArrow p rfl rfl))
  · refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      (homTo_comp_homSpaceMapOfEq α ha hb))).trans ((Category.assoc _ _ _).trans ?_)
    refine congrArg (strictFace α ha hb ≫ ·) (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact congrArg (homTo A a b ≫ ·) ((homSpaceMapOfEq_homSpaceArrow ψ rfl rfl).symm.trans
      (congrArg (· ≫ homSpaceArrow W _ _) (homSpaceMapOfEq_rfl ψ a b)))

/-- The same square, read over a map of the target. -/
private theorem strictOverSquare {Y : NUpleSimplicialSpace.{v} (n + 1)} {ψ : A ⟶ Y} {φ : Y ⟶ W}
    (e : p ≫ π = α ≫ ψ ≫ φ) (ha : objMap α s = a) (hb : objMap α t = b) :
    (homToMap p s t ≫ homSpaceArrow P (objMap p s) (objMap p t)) ≫ (curryMap π).app (op ⦋1⦌) =
      strictFace α ha hb ≫ homToMap ψ a b ≫
        PrTensor.BrTensPresentation.arrowsOver φ (objMap ψ a) (objMap ψ b) := by
  refine (strictSquare e ha hb).trans (congrArg (strictFace α ha hb ≫ ·) ?_)
  have h : homSpaceMap ψ a b ≫ homSpaceMap φ (objMap ψ a) (objMap ψ b) ≫
        homSpaceArrow W (objMap φ (objMap ψ a)) (objMap φ (objMap ψ b)) =
      homSpaceMap ψ a b ≫ homSpaceArrow Y (objMap ψ a) (objMap ψ b) ≫
        (curryMap φ).app (op ⦋1⦌) := by
    refine congrArg (homSpaceMap ψ a b ≫ ·) ?_
    rw [← homSpaceMapOfEq_rfl]
    exact homSpaceMapOfEq_homSpaceArrow φ rfl rfl
  refine (congrArg (fun f => (homTo A a b ≫ f) ≫ homSpaceArrow W _ _)
    (homSpaceMap_comp ψ φ a b)).trans ?_
  exact ((Category.assoc _ _ _).trans
    (congrArg (homTo A a b ≫ ·) ((Category.assoc _ _ _).trans h))).trans
      (Category.assoc _ _ _).symm

end Faces

section Named

/-- `f` carries the object `a` to `b`. It is a constant, so that two such statements are compared
argument by argument. -/
def MapsObj {n : ℕ} {X Y : NUpleSimplicialSpace.{v} n} (f : X ⟶ Y) (a : X.Obj) (b : Y.Obj) : Prop :=
  objMap f a = b

variable {n : ℕ} {G W : NUpleSimplicialSpace.{v} (n + 1)}

/-- Strict morphisms between two objects, sent to the arrows between named images. -/
def homToMapOfEq (φ : G ⟶ W) {x y : G.Obj} {x' y' : W.Obj} (hx : MapsObj φ x x')
    (hy : MapsObj φ y y') : Hom x y ⟶ W.homSpace x' y' :=
  homTo G x y ≫ homSpaceMapOfEq φ hx hy

/-- With the images themselves as names, `homToMapOfEq` is `homToMap`. -/
theorem homToMapOfEq_eq_homToMap {φ ψ : G ⟶ W} (h : φ = ψ) {x y : G.Obj}
    (hx : MapsObj φ x (objMap ψ x)) (hy : MapsObj φ y (objMap ψ y)) :
    homToMapOfEq φ hx hy = homToMap ψ x y := by
  subst h
  rfl

/-- The arrow of a strict morphism, between the images themselves. -/
theorem mapsObj_homToMap {φ ψ : G ⟶ W} (h : φ = ψ) {x y : G.Obj}
    (hx : MapsObj φ x (objMap ψ x)) (hy : MapsObj φ y (objMap ψ y)) (f : (Hom x y).Object) :
    MapsObj (homToMapOfEq φ hx hy) f (objMap (homToMap ψ x y) f) :=
  congrArg (objMap · f) (homToMapOfEq_eq_homToMap h hx hy)

variable {T A P : NUpleSimplicialSpace.{v} (n + 1)} {p : T ⟶ P} {π : P ⟶ W} {α : T ⟶ A}
  {s t : T.Obj} {a b : A.Obj}

/-- `strictSquare` between named images. -/
theorem strictSquareOfEq {ψ : A ⟶ W} (e : p ≫ π = α ≫ ψ) {a' b' : W.Obj} (ha : objMap α s = a)
    (hb : objMap α t = b) (ha' : MapsObj ψ a a') (hb' : MapsObj ψ b b') :
    (homToMap p s t ≫ homSpaceArrow P (objMap p s) (objMap p t)) ≫ (curryMap π).app (op ⦋1⦌) =
      strictFace α ha hb ≫ homToMapOfEq ψ ha' hb' ≫ homSpaceArrow W a' b' := by
  subst ha' hb'
  exact strictSquare e ha hb

/-- `strictOverSquare` between named images. -/
theorem strictOverSquareOfEq {Y : NUpleSimplicialSpace.{v} (n + 1)} {ψ : A ⟶ Y} {φ : Y ⟶ W}
    (e : p ≫ π = α ≫ ψ ≫ φ) {a' b' : Y.Obj} (ha : objMap α s = a) (hb : objMap α t = b)
    (ha' : MapsObj ψ a a') (hb' : MapsObj ψ b b') :
    (homToMap p s t ≫ homSpaceArrow P (objMap p s) (objMap p t)) ≫ (curryMap π).app (op ⦋1⦌) =
      strictFace α ha hb ≫ homToMapOfEq ψ ha' hb' ≫
        PrTensor.BrTensPresentation.arrowsOver φ a' b' := by
  subst ha' hb'
  exact strictOverSquare e ha hb

end Named

section Injective

variable {n : ℕ}

/-- A map injective in every degree. -/
def IsDegreewiseInjective {A B : NUpleSimplicialSpace.{v} n} (ι : A ⟶ B) : Prop :=
  ∀ k l, Function.Injective ((ι.app k).app l)

/-- A cell is a morphism between two objects when its image under an injective map is one between
their images. -/
theorem mem_homSubcomplex_of_isDegreewiseInjective {A B : NUpleSimplicialSpace.{v} (n + 1)}
    {ι : A ⟶ B} (hι : IsDegreewiseInjective ι) {s t : A.Obj} {k : Fin n → SimplexCategory}
    {l : SimplexCategoryᵒᵖ}
    (e : (((Canon.MultiSimplicialSpace.slice A).obj (op ⦋1⦌)).obj (op k)).obj l)
    (h : ((sliceMap ι (op ⦋1⦌)).app (op k)).app l e ∈
      (Canon.MultiSimplicialSpace.homSubcomplex (objMap ι s) (objMap ι t) k).obj l) :
    e ∈ (Canon.MultiSimplicialSpace.homSubcomplex s t k).obj l := by
  have key : ∀ (i : Fin 2) (z : A.Obj),
      (((Canon.MultiSimplicialSpace.slice B).map (SimplexCategory.δ i).op).app (op k)).app l
          (((sliceMap ι (op ⦋1⦌)).app (op k)).app l e) ∈
        (SSet.Subcomplex.ofSimplex
          (Canon.MultiSimplicialSpace.objectSimplex (objMap ι z) k)).obj l →
      (((Canon.MultiSimplicialSpace.slice A).map (SimplexCategory.δ i).op).app (op k)).app l e ∈
        (SSet.Subcomplex.ofSimplex (Canon.MultiSimplicialSpace.objectSimplex z k)).obj l := by
    intro i z hz
    obtain ⟨f, hf⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1 hz
    refine (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨f, hι _ _ ?_⟩
    refine Eq.trans ?_ ((hf.trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (ι.naturality _) _) e).symm))
    exact (NatTrans.naturality_apply _ _ _).trans
      (congrArg _ (Canon.MultiSimplicialSpace.map_degenerate ι z _))
  exact ⟨key 1 s h.1, key 0 t h.2⟩

/-- An injective map induces an injective map of strict morphisms. -/
theorem IsDegreewiseInjective.mapHom {A B : NUpleSimplicialSpace.{v} (n + 1)} {ι : A ⟶ B}
    (hι : IsDegreewiseInjective ι) (x y : A.Obj) :
    IsDegreewiseInjective (Canon.MultiSimplicialSpace.mapHom ι x y) := fun _ _ _ _ e =>
  Subtype.ext (hι _ _ (congrArg Subtype.val e))

/-- A strict morphism between images under an injective map lifts when its cell does. -/
theorem exists_strictHom {A B : NUpleSimplicialSpace.{v} (n + 1)} {ι : A ⟶ B}
    (hι : IsDegreewiseInjective ι) {s t : A.Obj}
    (ω : (Hom (objMap ι s) (objMap ι t)).Object) (e : Simplices A 1)
    (he : mapCell₁ ι e = ω.1) :
    ∃ v : (Hom s t).Object, objMap (mapHom ι s t) v = ω :=
  ⟨⟨e, mem_homSubcomplex_of_isDegreewiseInjective hι e ((congrArg (· ∈ _) he).mpr ω.2)⟩,
    Subtype.ext he⟩

/-- A strict 2-morphism between images under an injective map lifts when its cell does. -/
theorem exists_strictHom₂ {A B : NUpleSimplicialSpace.{v} (n + 2)} {ι : A ⟶ B}
    (hι : IsDegreewiseInjective ι) {s t : A.Obj} (v v' : (Hom s t).Object)
    (ω : (Hom (objMap (mapHom ι s t) v) (objMap (mapHom ι s t) v')).Object)
    (e : Simplices ((Canon.MultiSimplicialSpace.slice A).obj (op ⦋1⦌)) 1)
    (he : mapCell₂ ι e = cell ω) :
    ∃ w : (Hom v v').Object, objMap (mapHom (mapHom ι s t) v v') w = ω := by
  have hm := mem_homSubcomplex_of_isDegreewiseInjective hι (s := s) (t := t)
    (k := (Canon.MultiSimplex.cons n).obj (⦋1⦌, Canon.MultiSimplex.zero n)) (l := op ⦋0⦌) e
  exact exists_strictHom (hι.mapHom s t) ω
    ⟨e, hm ((congrArg (· ∈ _) he).mpr ω.1.2)⟩ (Subtype.ext he)

/-- A strict 3-morphism between images under an injective map lifts when its cell does. -/
theorem exists_strictHom₃ {A B : NUpleSimplicialSpace.{v} (n + 3)} {ι : A ⟶ B}
    (hι : IsDegreewiseInjective ι) {s t : A.Obj} {v v' : (Hom s t).Object}
    (w w' : (Hom v v').Object)
    (ω : (Hom (objMap (mapHom (mapHom ι s t) v v') w)
      (objMap (mapHom (mapHom ι s t) v v') w')).Object)
    (e : Simplices ((Canon.MultiSimplicialSpace.slice
      ((Canon.MultiSimplicialSpace.slice A).obj (op ⦋1⦌))).obj (op ⦋1⦌)) 1)
    (he : mapCell₃ ι e = cell₃ ω) :
    ∃ z : (Hom w w').Object, objMap (mapHom (mapHom (mapHom ι s t) v v') w w') z = ω := by
  have hm := mem_homSubcomplex_of_isDegreewiseInjective hι (s := s) (t := t)
    (k := (Canon.MultiSimplex.cons (n + 1)).obj
      (⦋1⦌, (Canon.MultiSimplex.cons n).obj (⦋1⦌, Canon.MultiSimplex.zero n)))
    (l := op ⦋0⦌) e
  exact exists_strictHom₂ (hι.mapHom s t) w w' ω
    ⟨e, hm ((congrArg (· ∈ _) he).mpr (cell ω).2)⟩ (Subtype.ext he)

/-- The inclusion of strict triangles is injective. -/
theorem isDegreewiseInjective_triι {X : NUpleSimplicialSpace.{v} (n + 1)} (x y z : X.Obj) :
    IsDegreewiseInjective (triι x y z) :=
  fun _ _ _ _ e => Subtype.ext e

end Injective

end BraidedDualizability.BrTensModel

end
