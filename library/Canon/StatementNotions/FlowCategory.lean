/-
The flow category of a diagram on the cube in the Burnside category.
-/
import Canon.Lemmas.Burnside.IsoOver
import Canon.Lemmas.StatementNotions.FlowCategory.Permutohedron
import Mathlib.CategoryTheory.Enriched.Basic
import Mathlib.Topology.Category.TopCat.Monoidal
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The flow category of a diagram on the cube

A flow category is a topological category in which the spaces of morphisms are manifolds with
corners, whose faces consist of composites. The flow categories over the cube have spaces of
morphisms that are made of permutohedra. Lawson, Lipshitz and Sarkar show that they are the same
thing as diagrams on the cube category `2^n` in the Burnside category. This file has the passage
from a diagram to a flow category.

* `StatementNotions.FlowCategory F`: the flow category of the diagram `F`.
* `StatementNotions.CubeFlowCategory n`: the cube flow category, which belongs to the constant
  diagram of a one-point set.
* `StatementNotions.cubicalFlowCategory F`: the flow category of `F` over the cube flow category.
-/

universe u

open CategoryTheory Bicategory

namespace StatementNotions

variable {n : ℕ}

/-- The objects of the flow category of a diagram `F` on the cube category `2^n` in the Burnside
category: the vertices `v` of the cube, each together with an element of the set `F(v)`. -/
def FlowCategory (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube n))
    Burnside.FiniteSet.{u}) : Type u :=
  Σ v : Burnside.Cube n, (F.obj ⟨v⟩).carrier

namespace FlowCategory

variable {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube n))
  Burnside.FiniteSet.{u}}

/-- The object that consists of a vertex and an element of the set at the vertex. -/
abbrev mk (v : Burnside.Cube n) (a : (F.obj ⟨v⟩).carrier) : FlowCategory F :=
  ⟨v, a⟩

/-- The vertex of the cube that belongs to an object. -/
abbrev vertex (x : FlowCategory F) : Burnside.Cube n :=
  x.1

/-- The element of the set at its vertex that belongs to an object. -/
abbrev element (x : FlowCategory F) : (F.obj ⟨x.vertex⟩).carrier :=
  x.2

variable {w x y z : FlowCategory F}

/-- A sheet from `x` to `y`: an element, with the source `x` and the target `y`, of the
correspondence of `F` on the morphism from the vertex of `x` to the vertex of `y`. If there is no
such morphism in the cube category, there is no sheet. -/
def Sheet (x y : FlowCategory F) : Type u :=
  Σ f : x.vertex ⟶ y.vertex, {a : (F.map f.toLoc).carrier //
    (F.map f.toLoc).source a = x.element ∧ (F.map f.toLoc).target a = y.element}

namespace Sheet

/-- The sheet from an object to itself: its element, seen in the correspondence of `F` on the
identity of its vertex. -/
def id (x : FlowCategory F) : Sheet x x :=
  ⟨𝟙 x.vertex, (F.mapId ⟨x.vertex⟩).toEquiv x.element, (F.mapId ⟨x.vertex⟩).source_comm _,
    (F.mapId ⟨x.vertex⟩).target_comm _⟩

/-- The composite of two sheets, by the composition 2-morphism of `F`. -/
def comp (a : Sheet x y) (b : Sheet y z) : Sheet x z :=
  ⟨a.1 ≫ b.1, (F.mapComp a.1.toLoc b.1.toLoc).toEquiv
      ⟨(b.2.1, a.2.1), a.2.2.2.trans b.2.2.1.symm⟩,
    ((F.mapComp a.1.toLoc b.1.toLoc).source_comm _).trans a.2.2.1,
    ((F.mapComp a.1.toLoc b.1.toLoc).target_comm _).trans b.2.2.2⟩

/-- Two sheets over one morphism of the cube category are equal if they are the same element. -/
theorem mk_eq_mk {f : x.vertex ⟶ y.vertex} {a b : {a : (F.map f.toLoc).carrier //
      (F.map f.toLoc).source a = x.element ∧ (F.map f.toLoc).target a = y.element}}
    (h : a.1 = b.1) : (⟨f, a⟩ : Sheet x y) = ⟨f, b⟩ :=
  congrArg (Sigma.mk f) (Subtype.ext h)

/-- The sheet from an object to itself is a left unit. -/
theorem id_comp (a : Sheet x y) : (id x).comp a = a :=
  mk_eq_mk (Burnside.compHom_id_left_apply F a.1 a.2.1 _ _)

/-- The sheet from an object to itself is a right unit. -/
theorem comp_id (a : Sheet x y) : a.comp (id y) = a :=
  mk_eq_mk (Burnside.compHom_id_right_apply F a.1 a.2.1 _ _)

/-- The composition of sheets is associative. -/
theorem comp_assoc (a : Sheet w x) (b : Sheet x y) (c : Sheet y z) :
    (a.comp b).comp c = a.comp (b.comp c) :=
  mk_eq_mk (Burnside.compHom_assoc_apply F a.1 b.1 c.1 rfl rfl rfl rfl a.2.1 b.2.1 c.2.1 _ _ _ _)

end Sheet

/-- The sheets form a discrete space. -/
instance topologicalSpaceSheet (x y : FlowCategory F) : TopologicalSpace (Sheet x y) :=
  ⊥

instance discreteTopology_sheet (x y : FlowCategory F) : DiscreteTopology (Sheet x y) :=
  ⟨rfl⟩

/-- The composition of sheets is continuous. -/
theorem Sheet.continuous_comp :
    Continuous fun s : Sheet x y × Sheet y z => s.1.comp s.2 :=
  continuous_of_discreteTopology

/-- The space of morphisms from `x` to `y`: one copy of the permutohedron on the coordinates that
are `1` at `x` and `0` at `y` for every sheet. -/
def homSpace (x y : FlowCategory F) : TopCat.{u} :=
  TopCat.of (Sheet x y × permutohedron (dropped x.vertex y.vertex))

/-- The flow category of a diagram `F` on the cube category `2^n` in the Burnside category, as a
topological category.

A morphism from `x` to `y` is a pair of an element, with the source `x` and the target `y`, of the
correspondence of `F` on the morphism from the vertex of `x` to the vertex of `y`, and of a point
of the permutohedron on the coordinates of the cube that are `1` at `x` and `0` at `y`. In the
composite of a morphism from `x` to `y` and a morphism from `y` to `z` the elements are composed by
the composition 2-morphism of `F`. The coordinates of its point that are `1` at `y` and `0` at `z`
are those of the second morphism, and the coordinates that are `1` at `x` and `0` at `y` are those
of the first one, raised by the number of the others. -/
instance enrichedCategory : EnrichedCategory TopCat.{u} (FlowCategory F) where
  Hom := homSpace
  id x := TopCat.ofHom
    (.const _ (Sheet.id x, ⟨0, (dropped_self x.vertex).symm ▸ zero_mem_permutohedron_empty⟩))
  comp x y z := TopCat.ofHom
    { toFun := fun p => (p.1.1.comp p.2.1,
        ⟨glue (dropped x.vertex y.vertex) (dropped y.vertex z.vertex) p.1.2 p.2.2,
          dropped_union_dropped p.1.1.1 p.2.1.1 ▸
            glue_mem_permutohedron (disjoint_dropped _ _ _) p.1.2.2 p.2.2.2⟩)
      continuous_toFun :=
        (Sheet.continuous_comp.comp (continuous_fst.prodMap continuous_fst)).prodMk
          ((continuous_glue.comp ((continuous_subtype_val.comp continuous_snd).prodMap
            (continuous_subtype_val.comp continuous_snd))).subtype_mk _) }
  id_comp x y := by
    ext p
    exact Prod.ext p.1.id_comp (Subtype.ext
      ((congrArg (fun S => glue S (dropped x.vertex y.vertex) (0 : Fin n → ℝ) p.2)
        (dropped_self x.vertex)).trans glue_empty_left))
  comp_id x y := by
    ext p
    exact Prod.ext p.1.comp_id (Subtype.ext
      ((congrArg (fun T => glue (dropped x.vertex y.vertex) T (p.2 : Fin n → ℝ) 0)
        (dropped_self y.vertex)).trans (glue_empty_right p.2.2)))
  assoc w x y z := by
    ext ⟨p, q, r⟩
    refine Prod.ext (p.1.comp_assoc q.1 r.1) (Subtype.ext ?_)
    change glue (dropped w.vertex y.vertex) _ (glue _ _ (p.2 : Fin n → ℝ) q.2) r.2 =
      glue _ (dropped x.vertex z.vertex) (p.2 : Fin n → ℝ) (glue _ _ q.2 r.2)
    rw [← dropped_union_dropped p.1.1 q.1.1, ← dropped_union_dropped q.1.1 r.1.1]
    exact glue_glue (disjoint_dropped _ _ _)

/-- The category underlying the topological category: the morphisms are the points of the spaces
of morphisms. -/
instance category : Category (FlowCategory F) where
  Hom x y := x ⟶[TopCat.{u}] y
  id x := eId TopCat.{u} x PUnit.unit
  comp {x y z} p q := eComp TopCat.{u} x y z (p, q)
  id_comp p := ConcreteCategory.congr_hom (e_id_comp TopCat.{u} _ _) p
  comp_id p := ConcreteCategory.congr_hom (e_comp_id TopCat.{u} _ _) p
  assoc p q r := ConcreteCategory.congr_hom (e_assoc TopCat.{u} _ _ _ _) (p, q, r)

/-- The topology of a space of morphisms. -/
instance topologicalSpaceHom (x y : FlowCategory F) : TopologicalSpace (x ⟶ y) :=
  (x ⟶[TopCat.{u}] y).str

end FlowCategory

/-- The constant diagram of a one-point set on the cube category `2^n`. -/
def pointDiagram (n : ℕ) :
    StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube n)) Burnside.FiniteSet.{u} :=
  let P : Burnside.FiniteSet.{u} := ⟨PUnit, inferInstance⟩
  .mk' {
    obj := fun _ => P
    map := fun _ => 𝟙 P
    map₂ := fun _ => 𝟙 (𝟙 P)
    mapComp := fun _ _ => (λ_ (𝟙 P)).hom
    map₂_leftUnitor := by simp
    map₂_rightUnitor := by simp [unitors_equal]
    map₂_associator := by simp [unitors_equal] }

/-- The cube flow category: the flow category of the constant diagram of a one-point set. Its
objects are the vertices of the cube, and the space of morphisms from `u` to `v` is a permutohedron
if `v ≤ u`, and empty otherwise. -/
abbrev CubeFlowCategory (n : ℕ) : Type u :=
  FlowCategory (pointDiagram.{u} n)

namespace FlowCategory

/-- The sheet of the cube flow category over a morphism of the cube category. -/
def pointSheet {x y : CubeFlowCategory.{u} n} (f : x.vertex ⟶ y.vertex) : x.Sheet y :=
  ⟨f, PUnit.unit, rfl, rfl⟩

/-- The cube flow category has at most one sheet from an object to another. -/
instance subsingleton_sheet (x y : CubeFlowCategory.{u} n) : Subsingleton (x.Sheet y) :=
  ⟨fun ⟨⟨⟨_⟩⟩, _⟩ ⟨⟨⟨_⟩⟩, _⟩ => Sheet.mk_eq_mk rfl⟩

/-- The sheet of the cube flow category beneath a sheet depends continuously on it. -/
theorem continuous_pointSheet {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube n))
    Burnside.FiniteSet.{u}} (x y : FlowCategory F) : Continuous fun s : x.Sheet y =>
      pointSheet (x := mk x.vertex PUnit.unit) (y := mk y.vertex PUnit.unit) s.1 :=
  continuous_of_discreteTopology

end FlowCategory

open FlowCategory in
/-- The **cubical flow category** of a diagram `F` on the cube category `2^n` in the Burnside
category: its flow category, together with the functor to the cube flow category that keeps the
vertex of an object and the point of a morphism.

Convention: Mathlib's `p ≫ q` is the source's `q ∘ p`; the grading is the number of ones of the vertex; the coordinates of the permutohedra are coordinates of the cube, not `1, …, k`; an identity has the point of the permutohedron on no coordinates.

See more: lawson-lipshitz-sarkar-burnside p.31
See more: lawson-lipshitz-sarkar-burnside p.32
See more: lawson-lipshitz-sarkar-burnside p.14 -/
def cubicalFlowCategory (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube n))
    Burnside.FiniteSet.{u}) :
    EnrichedFunctor TopCat.{u} (FlowCategory F) (CubeFlowCategory.{u} n) where
  obj x := mk x.vertex PUnit.unit
  map x y := TopCat.ofHom
    { toFun := fun f => (pointSheet f.1.1, f.2)
      continuous_toFun := ((continuous_pointSheet x y).comp continuous_fst).prodMk continuous_snd }
  map_id x := by
    ext
    exact Prod.ext (Subsingleton.elim _ _) rfl
  map_comp x y z := by
    ext
    exact Prod.ext (Subsingleton.elim _ _) rfl

/-- The functor from the flow category of a diagram to the cube flow category, as a functor of the
underlying categories. -/
def FlowCategory.toCube (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube n))
    Burnside.FiniteSet.{u}) : FlowCategory F ⥤ CubeFlowCategory.{u} n where
  obj := (cubicalFlowCategory F).obj
  map {x y} f := (cubicalFlowCategory F).map x y f
  map_id x := ConcreteCategory.congr_hom ((cubicalFlowCategory F).map_id x) PUnit.unit
  map_comp {x y z} f g :=
    ConcreteCategory.congr_hom ((cubicalFlowCategory F).map_comp x y z) (f, g)

end StatementNotions
