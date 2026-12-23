import Canon.Other.Proofs.HigherCategory.SimplicialSpace.Index
import Canon.Other.Proofs.HigherCategory.SegalSpace.Basic
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Groupoid
import Mathlib.CategoryTheory.Thin

/-!
# Diagrams of categories of strings

The homotopical part of the model of the Morita 3-category of finite tensor categories sees the
algebra only through a strict diagram of categories over finite pointed sets and two simplex
categories: at `(γ, [a], [b])` the category of strings of length `b` of arrows between diagrams on
`[a]`. This file states what is asked of one column, the simplicial category in `b`.
-/

universe w

open CategoryTheory Simplicial Opposite

namespace BraidedDualizability.BrTensModel.Universe

open Canon

/-- A diagram of categories over finite pointed sets and two copies of the simplex category,
contravariant in the latter. -/
abbrev TensorMoritaDiagram : Type (w + 1) :=
  SegalGamma × SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤ Cat.{w, w}

/-- The restriction functor of a simplicial category along a simplicial operator. -/
abbrev restrictFunctor (C : SimplexCategoryᵒᵖ ⥤ Cat.{w, w}) {a b : SimplexCategory} (f : a ⟶ b) :
    C.obj (op b) ⥤ C.obj (op a) :=
  (C.map f.op).toFunctor

/-- A simplicial category of strings: the category of points is a thin groupoid, restriction to a
vertex lifts isomorphisms, and a string of length `n + 1` is, up to a unique compatible
isomorphism, a string of length `n` followed by one of length `1`. -/
structure IsStringColumn (C : SimplexCategoryᵒᵖ ⥤ Cat.{w, w}) : Prop where
  /-- There is at most one morphism between two points. -/
  isThin : Quiver.IsThin (C.obj (op ⦋0⦌))
  /-- All morphisms between points are invertible. -/
  isGroupoid : IsGroupoid (C.obj (op ⦋0⦌))
  /-- Isomorphisms of vertices lift. -/
  exists_lift : ∀ {n : ℕ} (i : Fin (n + 1)) (x : C.obj (op ⦋n⦌)) (y : C.obj (op ⦋0⦌)),
    ((restrictFunctor C (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)).obj x ≅ y) →
      ∃ x', Nonempty (x ≅ x') ∧ (restrictFunctor C (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)).obj x' = y
  /-- A morphism of strings is known by its restrictions to the front and to the last edge. -/
  hom_ext : ∀ {n : ℕ} {x y : C.obj (op ⦋n + 1⦌)} (u v : x ⟶ y),
    (restrictFunctor C (SimplicialSpace.frontIncl n 1)).map u =
        (restrictFunctor C (SimplicialSpace.frontIncl n 1)).map v →
      (restrictFunctor C (SimplicialSpace.backIncl n 1)).map u =
        (restrictFunctor C (SimplicialSpace.backIncl n 1)).map v → u = v
  /-- Morphisms of the front and of the last edge combine. -/
  exists_hom : ∀ {n : ℕ} {x y : C.obj (op ⦋n + 1⦌)}
    (u : (restrictFunctor C (SimplicialSpace.frontIncl n 1)).obj x ⟶
      (restrictFunctor C (SimplicialSpace.frontIncl n 1)).obj y)
    (v : (restrictFunctor C (SimplicialSpace.backIncl n 1)).obj x ⟶
      (restrictFunctor C (SimplicialSpace.backIncl n 1)).obj y),
    ∃ w : x ⟶ y, (restrictFunctor C (SimplicialSpace.frontIncl n 1)).map w = u ∧
      (restrictFunctor C (SimplicialSpace.backIncl n 1)).map w = v
  /-- A string and an edge starting where it ends have a composite. -/
  exists_obj : ∀ {n : ℕ} (x : C.obj (op ⦋n⦌)) (y : C.obj (op ⦋1⦌)),
    (restrictFunctor C (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n))).obj x =
        (restrictFunctor C (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).obj y →
      ∃ z : C.obj (op ⦋n + 1⦌),
        Nonempty ((restrictFunctor C (SimplicialSpace.frontIncl n 1)).obj z ≅ x) ∧
          Nonempty ((restrictFunctor C (SimplicialSpace.backIncl n 1)).obj z ≅ y)

/-- An edge of a simplicial category which is, up to isomorphism, the first edge of a triangle
whose long edge is degenerate, and likewise the second edge of such a triangle. -/
def IsInvertibleString (C : SimplexCategoryᵒᵖ ⥤ Cat.{w, w}) (f : C.obj (op ⦋1⦌)) : Prop :=
  (∃ (s : C.obj (op ⦋2⦌)) (z : C.obj (op ⦋0⦌)),
      Nonempty ((restrictFunctor C (SimplexCategory.δ 2)).obj s ≅ f) ∧
        Nonempty ((restrictFunctor C (SimplexCategory.δ 1)).obj s ≅
          (restrictFunctor C (SimplexCategory.σ 0)).obj z)) ∧
    ∃ (t : C.obj (op ⦋2⦌)) (z : C.obj (op ⦋0⦌)),
      Nonempty ((restrictFunctor C (SimplexCategory.δ 0)).obj t ≅ f) ∧
        Nonempty ((restrictFunctor C (SimplexCategory.δ 1)).obj t ≅
          (restrictFunctor C (SimplexCategory.σ 0)).obj z)

namespace TensorMoritaDiagram

variable (P : TensorMoritaDiagram.{w})

/-- The simplicial category in the second simplicial direction. -/
abbrev column (γ : SegalGamma) (a : SimplexCategoryᵒᵖ) : SimplexCategoryᵒᵖ ⥤ Cat.{w, w} :=
  Prod.sectR a SimplexCategoryᵒᵖ ⋙ Prod.sectR γ (SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ) ⋙ P

/-- The hypotheses on a diagram for its strings to give a Segal space in the second direction,
constant over the points of the first one: every column is a category of strings and over a
point all edges are invertible and all morphisms are isomorphisms. -/
structure IsStringDiagram : Prop where
  /-- Each column is a simplicial category of strings. -/
  isStringColumn : ∀ γ a, IsStringColumn (P.column γ a)
  /-- Over a point every edge is invertible. -/
  isInvertibleString : ∀ γ (f : (P.column γ (op ⦋0⦌)).obj (op ⦋1⦌)),
    IsInvertibleString (P.column γ (op ⦋0⦌)) f
  /-- Over a point every morphism is invertible. -/
  isGroupoid : ∀ γ b, IsGroupoid ((P.column γ (op ⦋0⦌)).obj b)

end TensorMoritaDiagram

end BraidedDualizability.BrTensModel.Universe
