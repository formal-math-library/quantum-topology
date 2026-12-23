import Canon.Khovanov.SkewCube
import Canon.Lemmas.Khovanov.CubeSign
import Canon.Topology.Knot.Khovanov.Complex
import Canon.Topology.Knot.Khovanov.Cube.Sanity
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.Preadditive.SingleObj
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.ZMod.Basic

/-!
# Tests for skew cubes

The sign cube over the ring `ℤ`, seen as a category with one object, on a linearly ordered index
set, with its four edges on a square; the square with `1` on every edge, which is a skew cube
over the integers modulo `2` and is none over the integers; the cubes on a one-element index
set, which are the morphisms, and those on the empty index set, which are the objects.  The
sources' cubes: the cube of orientation modules, the tensor product of a commutative cube with a
skew cube, and the cube of a plane diagram.  The notion is `KhovanovB.SkewCube` with the same
fields.
-/

namespace CategoryTheory.SkewCube.Sanity

universe u v w

open CategoryTheory

variable {I : Type u} [DecidableEq I] {B : Type v} [Category.{w} B] [Preadditive B]

/-- In a category with one object every identification of objects is the unit of the ring. -/
theorem eqToHom_singleObj {R : Type} [Ring R] {x y : SingleObj R} (h : x = y) :
    @Eq R (eqToHom h) 1 := by
  subst h; rfl

/-! ### Examples -/

/-- The sign cube on a linearly ordered index set, over the ring `ℤ` as a category with one
object: on the edge from `L` to `La` it has the sign `KhovanovB.cubeSign L a`, which is `-1` to
the number of elements of `L` below `a`. -/
def signCube (I : Type u) [LinearOrder I] : SkewCube I (SingleObj ℤ) where
  obj _ := SingleObj.star ℤ
  map L a _ := KhovanovB.cubeSign L a
  anticomm L a b ha hb hab hba := by
    have hne : a ≠ b := fun e => hab (e ▸ Finset.mem_insert_self _ _)
    rw [SingleObj.comp_as_mul, SingleObj.comp_as_mul, SingleObj.comp_as_mul, eqToHom_singleObj]
    show KhovanovB.cubeSign (insert a L) b * KhovanovB.cubeSign L a +
      1 * KhovanovB.cubeSign (insert b L) a * KhovanovB.cubeSign L b = (0 : ℤ)
    rw [one_mul, mul_comm, KhovanovB.cubeSign_mul_insert L hne ha hb,
      mul_comm (KhovanovB.cubeSign L b), neg_add_cancel]

/-- The sign square: `-1` on the edge from `{0}` to `{0, 1}`, and `1` on the other three
edges. -/
theorem signCube_map_fin_two :
    (signCube (Fin 2)).map ∅ 0 (by decide) = (1 : ℤ) ∧
      (signCube (Fin 2)).map ∅ 1 (by decide) = (1 : ℤ) ∧
      (signCube (Fin 2)).map {0} 1 (by decide) = (-1 : ℤ) ∧
      (signCube (Fin 2)).map {1} 0 (by decide) = (1 : ℤ) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The two ways around a square need not vanish: some skew square over the integers has a
composite of two structure maps that is not zero. -/
theorem exists_skewCube_comp_ne_zero :
    ∃ V : SkewCube (Fin 2) (SingleObj ℤ),
      V.map ∅ 0 (by decide) ≫ V.map (insert 0 ∅) 1 (by decide) ≠ 0 :=
  ⟨signCube (Fin 2), by
    show KhovanovB.cubeSign (insert 0 ∅) (1 : Fin 2) * KhovanovB.cubeSign ∅ (0 : Fin 2) ≠ (0 : ℤ)
    decide⟩

/-- Over the integers modulo `2`, where a square anticommutes when it commutes, the square with
`1` on every edge is a skew cube. -/
theorem exists_skewCube_map_eq_one_zmod_two :
    ∃ V : SkewCube (Fin 2) (SingleObj (ZMod 2)),
      ∀ (L : Finset (Fin 2)) (a : Fin 2) (ha : a ∉ L), @Eq (ZMod 2) (V.map L a ha) 1 :=
  ⟨⟨fun _ => SingleObj.star _, fun _ _ _ => (1 : ZMod 2), fun L a b _ _ _ _ => by
    rw [SingleObj.comp_as_mul, SingleObj.comp_as_mul, SingleObj.comp_as_mul, eqToHom_singleObj]
    show (1 * 1 + 1 * 1 * 1 : ZMod 2) = 0
    decide⟩, fun _ _ _ => rfl⟩

/-- The skew cube of a morphism `f : X ⟶ Y`, on an index set with one element: `X` at the empty
subset, `Y` at the whole set, and `f` between them.  It has no square. -/
def ofHom {X Y : B} (f : X ⟶ Y) : SkewCube Unit B where
  obj L := if L = ∅ then X else Y
  map L a ha := eqToHom (if_pos (Finset.eq_empty_of_forall_notMem fun _ => ha)) ≫ f ≫
    eqToHom (if_neg (Finset.insert_ne_empty a L)).symm
  anticomm L a _ _ _ hab _ := absurd (Finset.mem_insert_self a L) hab

/-- The two objects of the skew cube of `f : X ⟶ Y` are `X` and `Y`. -/
theorem ofHom_obj {X Y : B} (f : X ⟶ Y) :
    (ofHom f).obj ∅ = X ∧ (ofHom f).obj (insert () ∅) = Y :=
  ⟨(if_pos rfl : (if (∅ : Finset Unit) = ∅ then X else Y) = X),
    (if_neg (Finset.insert_ne_empty () ∅) : (if insert () (∅ : Finset Unit) = ∅ then X else Y) = Y)⟩

/-- Every morphism `f : X ⟶ Y` is the structure map of a skew cube on an index set with one
element, from the object at the empty subset to the object at the whole set. -/
theorem exists_skewCube_of_hom {X Y : B} (f : X ⟶ Y) :
    ∃ (V : SkewCube Unit B) (hX : V.obj ∅ = X) (hY : V.obj (insert () ∅) = Y),
      V.map ∅ () (Finset.notMem_empty _) = eqToHom hX ≫ f ≫ eqToHom hY.symm :=
  ⟨ofHom f, (ofHom_obj f).1, (ofHom_obj f).2, rfl⟩

/-- Two morphisms with the same skew cube are equal. -/
theorem ofHom_injective {X Y : B} : Function.Injective (ofHom : (X ⟶ Y) → SkewCube Unit B) := by
  intro f g h
  have h' := congrFun (congrFun (congrFun (eq_of_heq ((SkewCube.mk.injEq ..).mp h).2) ∅) ())
    (Finset.notMem_empty _)
  simpa only [Iso.cancel_iso_hom_left, Iso.cancel_iso_hom_right, eqToHom_comp_iff,
    comp_eqToHom_iff, Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, Category.comp_id] using h'

/-- The structure map goes from the object at `L` to the object at `La`.  Over the abelian
groups, with the integers at the empty subset and the integers modulo `2` at the whole
one-element set, there are two skew cubes, with the reduction modulo `2` and with zero as
structure map; a map the other way, from the integers modulo `2` to the integers, could only be
zero. -/
theorem exists_skewCube_ne_of_obj_eq :
    ∃ V W : SkewCube Unit (ModuleCat ℤ), V.obj = W.obj ∧ V.obj ∅ = ModuleCat.of ℤ ℤ ∧
      V.obj (insert () ∅) = ModuleCat.of ℤ (ZMod 2) ∧ V ≠ W := by
  refine ⟨ofHom (ModuleCat.ofHom (Int.castAddHom (ZMod 2)).toIntLinearMap :
    ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ (ZMod 2)), ofHom 0, rfl, (ofHom_obj _).1, (ofHom_obj _).2,
    fun h => ?_⟩
  have h1 := congrArg (fun g => g.hom (1 : ℤ)) (ofHom_injective h)
  exact absurd h1 (by decide)

/-- On the empty index set a skew cube is its one object. -/
theorem eq_of_isEmpty [IsEmpty I] (V W : SkewCube I B) (h : V.obj ∅ = W.obj ∅) : V = W := by
  obtain ⟨objV, mapV, _⟩ := V
  obtain ⟨objW, mapW, _⟩ := W
  obtain rfl : objV = objW := funext fun L => by
    rw [Finset.eq_empty_of_isEmpty L]; exact h
  congr
  funext L a
  exact isEmptyElim a

/-! ### What fails, and what the law gives -/

/-- Over the integers the square with `1` on every edge is no skew cube: the two ways around it
add up to `2`. -/
theorem not_exists_skewCube_map_eq_one :
    ¬ ∃ V : SkewCube (Fin 2) (SingleObj ℤ),
      ∀ (L : Finset (Fin 2)) (a : Fin 2) (ha : a ∉ L), @Eq ℤ (V.map L a ha) 1 := by
  rintro ⟨V, hV⟩
  have h := V.anticomm ∅ 0 1 (by decide) (by decide) (by decide) (by decide)
  rw [SingleObj.comp_as_mul, SingleObj.comp_as_mul, SingleObj.comp_as_mul, hV, hV, hV, hV,
    eqToHom_singleObj] at h
  have h' : (1 * 1 + 1 * 1 * 1 : ℤ) = 0 := h
  exact absurd h' (by decide)

/-- If a square of a skew cube commutes as well, twice its composite is zero. -/
theorem two_nsmul_comp_eq_zero_of_comm (V : SkewCube I B) (L : Finset I) (a b : I) (ha : a ∉ L)
    (hb : b ∉ L) (hab : b ∉ insert a L) (hba : a ∉ insert b L)
    (h : V.map L a ha ≫ V.map (insert a L) b hab = V.map L b hb ≫ V.map (insert b L) a hba ≫
      eqToHom (congrArg V.obj (Finset.insert_comm a b L))) :
    2 • (V.map L a ha ≫ V.map (insert a L) b hab) = 0 := by
  have h' := V.anticomm L a b ha hb hab hba
  rw [← h] at h'
  rw [two_nsmul]
  exact h'

/-! ### The cubes of the sources -/

/-- The cube of orientation modules.  The orientation modules `Khovanov.OrientationModule k L`
of the subsets of `I`, with the maps `Khovanov.orientationMap` along the edges, are the objects
and the structure maps of a skew cube. -/
theorem exists_skewCube_orientationModule (k : Type u) [CommRing k] (I : Type v)
    [DecidableEq I] :
    ∃ V : SkewCube I (ModuleCat.{max v u} k),
      (∀ L : Finset I, V.obj L = ModuleCat.of k (Khovanov.OrientationModule k L)) ∧
        ∀ (L : Finset I) (a : I) (ha : a ∉ L), HEq (V.map L a ha)
          (ModuleCat.ofHom (Khovanov.orientationMap k L a ha)) := by
  have hc : ∀ (L₁ L₂ : Finset I) (h : L₁ = L₂) (x : Khovanov.OrientationModule k L₁),
      (eqToHom (congrArg (fun L => ModuleCat.of k (Khovanov.OrientationModule k L)) h)).hom x =
        cast (congrArg (Khovanov.OrientationModule k) h) x := by
    intro _ _ h x; subst h; rfl
  refine ⟨⟨fun L => ModuleCat.of k (Khovanov.OrientationModule k L),
    fun L a ha => ModuleCat.ofHom (Khovanov.orientationMap k L a ha),
    fun L a b ha hb hab hba => ModuleCat.hom_ext (LinearMap.ext fun v => ?_)⟩, fun _ => rfl,
    fun _ _ _ => HEq.rfl⟩
  have h := Khovanov.OrientationSanity.orientationMap_anticomm k L a b ha hb hab hba v
  have hv : (ModuleCat.ofHom (Khovanov.orientationMap k L a ha) ≫
      ModuleCat.ofHom (Khovanov.orientationMap k (insert a L) b hab) +
      ModuleCat.ofHom (Khovanov.orientationMap k L b hb) ≫
        ModuleCat.ofHom (Khovanov.orientationMap k (insert b L) a hba) ≫
          eqToHom (congrArg (fun L => ModuleCat.of k (Khovanov.OrientationModule k L))
            (Finset.insert_comm a b L))).hom v =
      Khovanov.orientationMap k (insert a L) b hab (Khovanov.orientationMap k L a ha v) +
        (eqToHom (congrArg (fun L => ModuleCat.of k (Khovanov.OrientationModule k L))
          (Finset.insert_comm a b L))).hom
          (Khovanov.orientationMap k (insert b L) a hba (Khovanov.orientationMap k L b hb v)) :=
    rfl
  rw [hv, hc _ _ (Finset.insert_comm a b L), h, neg_add_cancel]
  rfl

/-- The tensor product of a skew cube with a commutative cube is a skew cube: at `L` it has the
tensor product of the two objects, and on an edge the tensor product of the two structure
maps. -/
theorem tensorComm_obj_map [MonoidalCategory B] [MonoidalPreadditive B] (W : SkewCube I B)
    (V : CommCube I B) :
    (∀ L, (W.tensorComm V).obj L = MonoidalCategory.tensorObj (W.obj L) (V.obj L)) ∧
      ∀ L a ha, (W.tensorComm V).map L a ha =
        MonoidalCategory.tensorHom (W.map L a ha) (V.structureMap L a) :=
  ⟨fun _ => rfl, fun _ _ _ => rfl⟩

/-- The cube of a link diagram.  For a cube of resolutions `Q` of a plane diagram `D`, the
modules of the resolutions, without their gradings, and the maps of `Q` along the edges, each
with the orientation sign `Khovanov.PlaneDiagram.crossingOrderSign` of its edge, make a skew cube
on the set of crossings of `D`. -/
theorem exists_skewCube_of_cubeOfResolutions {D : Khovanov.PlaneDiagram}
    (Q : D.CubeOfResolutions) :
    ∃ V : SkewCube D.crossingFinset (ModuleCat.{0} Khovanov.GroundRing),
      ∀ (L : Finset D.crossingFinset) (a : D.crossingFinset) (ha : a ∉ L),
        ∃ (h : V.obj L = Khovanov.GradedModule.toModuleCat.obj (Q.toCommCube.obj L))
          (h' : V.obj (insert a L) =
            Khovanov.GradedModule.toModuleCat.obj (Q.toCommCube.obj (insert a L))),
          V.map L a ha = eqToHom h ≫ (D.crossingOrderSign L a •
            Khovanov.GradedModule.toModuleCat.map (Q.toCommCube.structureMap L a)) ≫
              eqToHom h'.symm :=
  ⟨Q.signedCube, fun _ _ _ => ⟨rfl, rfl, ((Category.id_comp _).trans (Category.comp_id _)).symm⟩⟩

/-! ### The other form of the notion -/

/-- A skew cube is a `KhovanovB.SkewCube` with the same objects, structure maps and law. -/
def equivB : SkewCube I B ≃ KhovanovB.SkewCube I B where
  toFun V := ⟨V.obj, V.map, V.anticomm⟩
  invFun W := ⟨W.obj, W.map, W.anticomm⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The correspondence with `KhovanovB.SkewCube` keeps the objects and the structure maps. -/
theorem equivB_apply (V : SkewCube I B) :
    (equivB V).obj = V.obj ∧ ∀ L a ha, (equivB V).map L a ha = V.map L a ha :=
  ⟨rfl, fun _ _ _ => rfl⟩

end CategoryTheory.SkewCube.Sanity
