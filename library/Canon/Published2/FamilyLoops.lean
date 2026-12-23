import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.Homotopy.HomotopyGroup

/-!
# Loops in a presheaf of families

A space can be described by its continuous families, one presheaf on topological spaces. Its loop
spaces then have a description by families too: a family of loops with parameters in `P` is a family
over the product of `P` with a cube that is constant on the boundary of the cube.
-/

open CategoryTheory Opposite
open scoped unitInterval

universe u

namespace Published2.FamilyLoops

/-- A family of `q`-fold **loops** in a presheaf `F` on topological spaces, with parameters in the
space `P`. The base point is an element `b` of `F` over a point. The family is an element of `F`
over the product of `P` with the `q`-dimensional cube, and over the product of `P` with the boundary
of the cube it is the pullback of `b`. When `F` consists of the continuous maps to a pointed space,
these are the continuous families of maps of the cube that send its boundary to the base point.

See more: schommer-pries-invertible-tft p.27
See more: gmtw-homotopy-type-cobordism p.8
Convention: the family is constant on the boundary itself, not only near it. -/
@[ext]
structure LoopFamily (F : TopCat.{0}ᵒᵖ ⥤ Type u) (b : F.obj (op (TopCat.of PUnit))) (q : ℕ)
    (P : TopCat.{0}) where
  /-- The family over the product with the cube. -/
  family : F.obj (op (TopCat.of (P × (Fin q → I))))
  /-- On the boundary of the cube the family is constant. -/
  restrict_boundary :
    F.map (TopCat.ofHom (.prodMap (.id P) (.restrict (Cube.boundary (Fin q)) (.id _)))).op family =
      F.map (TopCat.ofHom (.const _ PUnit.unit)).op b

variable {F G : TopCat.{0}ᵒᵖ ⥤ Type u}

/-- The presheaf of `q`-fold **loops** in a presheaf `F` on topological spaces, based at the element
`b` of `F` over a point. A map of parameter spaces pulls families of loops back.

See more: schommer-pries-invertible-tft p.27 -/
def loops (F : TopCat.{0}ᵒᵖ ⥤ Type u) (b : F.obj (op (TopCat.of PUnit))) (q : ℕ) :
    TopCat.{0}ᵒᵖ ⥤ Type u where
  obj P := LoopFamily F b q P.unop
  map f := ↾fun s =>
    { family := F.map (TopCat.ofHom (.prodMap f.unop.hom (.id _))).op s.family
      restrict_boundary := by
        have h := congrArg (F.map (TopCat.ofHom (.prodMap f.unop.hom (.id _))).op)
          s.restrict_boundary
        simp only [← Functor.map_comp_apply] at h ⊢
        exact h }
  map_id P := by
    ext s
    exact F.map_id_apply _ s.family
  map_comp f g := by
    ext s
    exact F.map_comp_apply (TopCat.ofHom (.prodMap f.unop.hom (.id _))).op
      (TopCat.ofHom (.prodMap g.unop.hom (.id _))).op s.family

/-- The map of **loops** induced by a map `η` of presheaves that sends the base point `b` to the
base point `b'`.

See more: schommer-pries-invertible-tft p.27 -/
def loopsMap (η : F ⟶ G) {b : F.obj (op (TopCat.of PUnit))} {b' : G.obj (op (TopCat.of PUnit))}
    (h : η.app _ b = b') (q : ℕ) : loops F b q ⟶ loops G b' q where
  app P := ↾fun s =>
    { family := η.app _ s.family
      restrict_boundary := by
        subst h
        rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
        exact congrArg (η.app _) s.restrict_boundary }
  naturality P Q f := by
    ext s
    have h := NatTrans.naturality_apply η
      (TopCat.ofHom (.prodMap f.unop.hom (.id (Fin q → I)))).op s.family
    exact LoopFamily.ext h

end Published2.FamilyLoops
