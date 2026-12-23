/-
The Turaev–Viro theory of dimensions one, two and three, by its state sums.
-/
import Canon.Bordism.BordismBicat
import Canon.Bordism.Circle
import Canon.CategoryTheory.Bicategory.Linear.PseudomonoidCategory
import Canon.FurtherNotions.CirclePseudomonoid
import Canon.TensorCat.DrinfeldCenter.Rigid
import Canon.TensorCat.DrinfeldCenter.InducedPivotal
import Canon.TensorCat.GlobalDimension
import Canon.TensorCat.PivotalTwist
import Canon.TensorCat.Ribbon
import Canon.TuraevViro.Extended.RelativeTriangulation
import Canon.TuraevViro.ExtendedTheory.Colouring

/-!
# The extended Turaev–Viro theory

The Turaev–Viro theory of a spherical fusion category `C` assigns to a surface with boundary
circles coloured in the Drinfeld centre of `C` the image of the cylinder operator on the state
space of a triangulation, and to a cobordism with corners its state sum.  A symmetric monoidal
homomorphism is this theory when it has these values and the colours are multiplied, exchanged and
twisted on surfaces as in the centre.

## Main definitions

* `TuraevViro.circles n`, `TuraevViro.markedPoint`: the disjoint union of `n` circles and
  the point `1` of each.
* `Supplements.circleProduct`: the functor from objects of the category of the circle, one for
  each of `n` circles, to the category of their disjoint union.
* `TuraevViro.IsExtendedTheory`: the homomorphism is the extended Turaev–Viro theory.
-/

open CategoryTheory Bicategory MonoidalCategory BordismB TensorCat
open scoped CategoryTheory.Prod

universe w v u v' u'

noncomputable section

namespace TuraevViro

/-- The circle as an object of the bordism bicategory. -/
def circleObj : (BordismBicat 1).carrier :=
  Oriented.CobBicat.of BordismB.circle

/-- The disjoint union of `n` circles, bracketed to the right, with the empty manifold last. -/
def circles : ℕ → (BordismBicat 1).carrier
  | 0 => (BordismBicat 1).monoidal.tensorUnit.unit
  | n + 1 => (BordismBicat 1).monoidal.tensorObj circleObj (circles n)

/-- The point `1` of each of the circles. -/
def markedPoint : ∀ n, Fin n → (Oriented.CobBicat.as (circles n)).carrier
  | 0 => Fin.elim0
  | n + 1 => Fin.cases (Sum.inl (1 : Circle)) fun i => Sum.inr (markedPoint n i)

variable {k : Type w} [Field k] {V : FinSemisimpleLinCat.DeligneSymMonBicat.{w, v', u'} k}
  (Z : SymmetricMonoidalHomomorphism (BordismBicat 1) V.toSymMonBicat)

/-- The comparison `1 ⟶ Z(∅)` of the homomorphism, as a functor. -/
abbrev unitMap : V.monoidal.tensorUnit.unit ⟶
    V.imageObj Z (BordismBicat 1).monoidal.tensorUnit.unit :=
  Z.ι.hom

/-- The comparison `Z(a) ⊠ Z(b) ⟶ Z(a ⊔ b)` of the homomorphism, as a functor. -/
abbrev tensorMap (a b : (BordismBicat 1).carrier) :
    V.monoidal.tensorObj (V.imageObj Z a) (V.imageObj Z b) ⟶
      V.imageObj Z ((BordismBicat 1).monoidal.tensorObj a b) :=
  Z.χApp a b

/-- For a category `A`, categories `X n`, a functor `u : 1 ⟶ X 0` and functors
`t n : A ⊠ X n ⟶ X (n + 1)`: the object of `X n` with the entries `x`. -/
def colourObject {A : FinSemisimpleLinCat.{w, v', u'} k}
    {X : ℕ → FinSemisimpleLinCat.{w, v', u'} k} (u : V.monoidal.tensorUnit.unit ⟶ X 0)
    (t : ∀ n, V.monoidal.tensorObj A (X n) ⟶ X (n + 1)) : ∀ n, (Fin n → A) → (X n).carrier
  | 0, _ => u.functor.obj V.unitObj
  | n + 1, x => (t n).functor.obj (V.box.pure (x 0) (colourObject u t n fun j => x j.succ))

/-- The morphism given by a morphism of each entry. -/
def colourHom {A : FinSemisimpleLinCat.{w, v', u'} k}
    {X : ℕ → FinSemisimpleLinCat.{w, v', u'} k} (u : V.monoidal.tensorUnit.unit ⟶ X 0)
    (t : ∀ n, V.monoidal.tensorObj A (X n) ⟶ X (n + 1)) : ∀ n {x y : Fin n → A},
      (∀ j, x j ⟶ y j) → (colourObject u t n x ⟶ colourObject u t n y)
  | 0, _, _, _ => 𝟙 _
  | n + 1, _, _, g => (t n).functor.map
      (V.box.pureHom (g 0) (colourHom u t n fun j => g j.succ))

theorem colourHom_id {A : FinSemisimpleLinCat.{w, v', u'} k}
    {X : ℕ → FinSemisimpleLinCat.{w, v', u'} k} (u : V.monoidal.tensorUnit.unit ⟶ X 0)
    (t : ∀ n, V.monoidal.tensorObj A (X n) ⟶ X (n + 1)) :
    ∀ n (x : Fin n → A), colourHom u t n (fun j => 𝟙 (x j)) = 𝟙 (colourObject u t n x)
  | 0, _ => rfl
  | n + 1, x => by
    show (t n).functor.map _ = _
    rw [colourHom_id u t n fun j => x j.succ]
    exact (congrArg _ ((V.box.box _ _).map_id _)).trans (CategoryTheory.Functor.map_id _ _)

theorem colourHom_comp {A : FinSemisimpleLinCat.{w, v', u'} k}
    {X : ℕ → FinSemisimpleLinCat.{w, v', u'} k} (u : V.monoidal.tensorUnit.unit ⟶ X 0)
    (t : ∀ n, V.monoidal.tensorObj A (X n) ⟶ X (n + 1)) : ∀ n {x y z : Fin n → A}
      (g : ∀ j, x j ⟶ y j) (h : ∀ j, y j ⟶ z j),
      colourHom u t n (fun j => g j ≫ h j) = colourHom u t n g ≫ colourHom u t n h
  | 0, _, _, _, _, _ => (Category.id_comp _).symm
  | n + 1, x, y, z, g, h => by
    show (t n).functor.map _ = _
    rw [colourHom_comp u t n (fun j => g j.succ) fun j => h j.succ]
    exact (congrArg _ ((V.box.box _ _).map_comp (_ ×ₘ _) (_ ×ₘ _))).trans
      (CategoryTheory.Functor.map_comp _ _ _)

/-- The functor that the homomorphism assigns to a surface from the empty manifold to `n`
circles. -/
abbrev surfaceMap {n : ℕ} (f : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ circles n) :
    V.imageObj Z (BordismBicat 1).monoidal.tensorUnit.unit ⟶ V.imageObj Z (circles n) :=
  Z.map f

/-- The value of a surface from the empty manifold to `n` circles, at the generator. -/
def surfaceObject {n : ℕ} (f : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ circles n) :
    (V.imageObj Z (circles n)).carrier :=
  (surfaceMap Z f).functor.obj ((unitMap Z).functor.obj V.unitObj)

/-- The component at the generator of the natural transformation of a cobordism with corners. -/
def cobordismValue {n : ℕ} {f f' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ circles n}
    (η : f ⟶ f') : surfaceObject Z f ⟶ surfaceObject Z f' :=
  let t : (surfaceMap Z f).functor ⟶ (surfaceMap Z f').functor := Z.map₂ η
  t.app ((unitMap Z).functor.obj V.unitObj)

end TuraevViro

namespace Supplements

open TuraevViro

variable {k : Type w} [Field k] {V : FinSemisimpleLinCat.DeligneSymMonBicat.{w, v', u'} k}
  (Z : SymmetricMonoidalHomomorphism (BordismBicat 1) V.toSymMonBicat)

/-- The functor which sends objects of the category of the circle, one for each of `n` circles, to
their exterior product in the category of the disjoint union: the generator for no circle, and for
`n + 1` circles the image of the exterior product of the first object and that of the others.

It is the part of the source's tensor product that comes before the pair of pants: first `⊠`, then
the equivalence with the category of the union.  No surface is applied, so the objects stay on
separate circles.

See more: carqueville-runkel-introductory-lectures-tqft p.35
See more: carqueville-runkel-introductory-lectures-tqft p.36
Convention: of the functor `T` in (3.49) only `⊠` and the equivalence `C ⊠ C ≃ Z(S¹ ⊔ S¹)`, for `n` circles; the value `Z(Φ)` of the pair of pants is not applied. The circles are bracketed to the right with the empty manifold last. -/
def circleProduct (n : ℕ) :
    (Fin n → (V.imageObj Z circleObj).carrier) ⥤ (V.imageObj Z (circles n)).carrier where
  obj x := colourObject (unitMap Z) (fun m => tensorMap Z circleObj (circles m)) n x
  map g := colourHom (unitMap Z) (fun m => tensorMap Z circleObj (circles m)) n g
  map_id x := colourHom_id (unitMap Z) (fun m => tensorMap Z circleObj (circles m)) n x
  map_comp g h := colourHom_comp (unitMap Z) (fun m => tensorMap Z circleObj (circles m)) n g h

end Supplements

namespace TuraevViro

open Supplements

/-- Surfaces and cobordisms are triangulated with their own orientations, not reversed. -/
abbrev ownOrientation : Bool := false

/-- The space of the theory on an extended surface with coloured discs: the image of the operator
of the cylinder. -/
abbrev theorySpace (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
    {D' V' E' F' : Type} [Finite D'] (M : CombinatorialMapB D' V' E' F')
    (o : StringNet.Orientation M) (base : {b : F' → D' // ∀ f, M.face (b f) = f})
    (Y : F' → Option (Center C))
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}) :
    Submodule k (StringNet.extendedStateSpace k C M o base Y) :=
  LinearMap.range (cylinderOperator k M o base Y r)

variable {k : Type w} [Field k] [IsAlgClosed k]
  {V : FinSemisimpleLinCat.DeligneSymMonBicat.{w, v, max u v} k}
  (Z : SymmetricMonoidalHomomorphism (BordismBicat 1) V.toSymMonBicat)
  (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

/-- The twist of the centre: that of the pivotal structure that it gets from `C`. -/
abbrev centreTwist : 𝟭 (DrinfeldCenter C) ≅ 𝟭 (DrinfeldCenter C) :=
  pivotalTwist (C := DrinfeldCenter C) PivotalCategoryB.pivotalIso
    PivotalCategoryB.pivotalIso_naturality

/-- The symmetric monoidal homomorphism `Z` on the bordisms of dimensions one, two and three is the
**extended Turaev–Viro theory** of the spherical fusion category `C`: the extension of that theory
to surfaces with boundary circles and 3-manifolds with corners, with colours in the Drinfeld centre.
Here `r` are square roots of the dimensions of the simple objects, and `D` is a square root of
`dim C`.

Every spherical fusion category `C` of non-zero dimension over an algebraically closed field has
such a homomorphism, for all `r` and `D`, and only one up to equivalence
(`TuraevViro.exists_isExtendedTheory_of_ne_zero`).

* Gluing a pair of pants to two circles multiplies their colours, its half twist exchanges them by
  the braiding of the centre, a Dehn twist acts by the twist of the induced pivotal structure, and
  the disc has the unit as its colour: there is a braided linear functor that respects the twists
  from the centre to the balanced braided category that `Z` makes of the circle.
* For every surface from the empty manifold to `n` circles, every triangulation `T` of it with
  marked points at `1` and every colouring `Y` of the circles, the vectors of the surface are
  linearly isomorphic to the image of the operator of the cylinder on the state space of `T`,
  naturally in `Y`.  A vector is a morphism from the object of the dual colours to the value of the
  surface; a linear functor `e` takes colours to the category of the circle.
* For every cobordism with corners between two such surfaces and every triangulation of it, with a
  tube along each side, these isomorphisms carry the natural transformation of `Z` to the state sum.

Neither functor is asked to be an equivalence, and the two are not asked to agree.  That the circle
has the centre as its category is a theorem of the source, and it holds for every such `Z` if
`dim C` is non-zero (`TuraevViro.IsExtendedTheory.isBalancedCategoryOfImage_center`).  Surfaces and
3-manifolds are triangulated with their own orientations.  Disjoint union and the other gluings are
those of bordisms, which `Z` respects; a surface with incoming circles is one of those above once
these are bent, and diffeomorphisms act by their mapping cylinders.  The source has `dim C`
non-zero; for dimension zero nothing is meant.

See more: kirillov-balsam-turaev-viro-extended-tqft p.22
See more: kirillov-balsam-turaev-viro-extended-tqft p.24
See more: kirillov-balsam-turaev-viro-extended-tqft p.30
Convention: colours multiply, braid, twist as in `Z(C)` by a functor to `Z(S¹)`, an equivalence (proved); dual colours by a linear functor; gluing, duality by functoriality; surfaces from `∅`, others bent; dim C ≠ 0; own orientation; triangulated off discs, tubes collapsed; diffeos: cylinders; discs numbered -/
def IsExtendedTheory
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
    (D : {D : k // TensorCat.IsGlobalDimension k C D}) : Prop :=
  ((∃ P : BalancedPseudomonoid (BordismBicat 1), FurtherNotions.IsCirclePseudomonoid P) ∧
    ∀ P : BalancedPseudomonoid (BordismBicat 1), FurtherNotions.IsCirclePseudomonoid P →
      ∃ (A : Type (max u v)) (_ : Category.{v} A) (_ : Preadditive A) (_ : Linear k A)
        (_ : MonoidalCategory A) (_ : BraidedCategory A) (θ : 𝟭 A ≅ 𝟭 A)
        (G : DrinfeldCenter C ⥤ A) (_ : G.Braided) (_ : G.Additive) (_ : G.Linear k),
        V.IsBalancedCategoryOfImage Z P A θ ∧ PreservesTwist G (centreTwist C) θ) ∧
  ∃ (e : DrinfeldCenter C ⥤ (V.imageObj Z circleObj).carrier) (_ : e.Additive) (_ : e.Linear k)
    (Φ : ∀ (n : ℕ) (f : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ circles n)
      (T : SurfaceTriangulation ownOrientation f (markedPoint n)) (Y : colouring T.closure C),
      ((circleProduct Z n).obj (fun j => e.obj ((Y j)ᘁ)) ⟶ surfaceObject Z f) ≃ₗ[k]
        theorySpace k T.closure.toMap T.closure.orientation T.closure.base
          (T.closure.colours fun j => (Y j : Center C)) ⟨r.1, r.2.1⟩),
    (∀ (n : ℕ) (f : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ circles n)
      (T : SurfaceTriangulation ownOrientation f (markedPoint n))
      (Y Y' : colouring T.closure C) (g : ∀ j, Y j ⟶ Y' j)
      (x : (circleProduct Z n).obj (fun j => e.obj ((Y j)ᘁ)) ⟶ surfaceObject Z f),
      (Φ n f T Y' ((circleProduct Z n).map (fun j => e.map ((g j)ᘁ)) ≫ x)).1 =
        T.closure.colourMap k (fun j => g j) (Φ n f T Y x).1) ∧
    ∀ (n : ℕ) (f f' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ circles n) (η : f ⟶ f')
      (W : TwoBordism f f'), TwoBordism.Class.mk W = η →
      ∀ (T : SurfaceTriangulation ownOrientation f (markedPoint n))
        (T' : SurfaceTriangulation ownOrientation f' (markedPoint n)) (m : ℕ)
        (L : AbstractSimplicialComplex (Fin m)) (Q : Set (Fin 4 → Fin m))
        (K : RelativeTriangulation W T T' L Q) (Y : colouring T.closure C)
        (x : (circleProduct Z n).obj (fun j => e.obj ((Y j)ᘁ)) ⟶ surfaceObject Z f),
        K.value k (fun j => (Y j : Center C)) r D (Φ n f T Y x).1 =
          (Φ n f' T' Y (x ≫ cobordismValue Z η)).1

end TuraevViro
