import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.Covering.Basic

open CategoryTheory
universe u

namespace TopCat

/-- Milne's `Cov(X)`: covering spaces `ψ : Y → X` with finitely many connected components, and
covering-space maps over `X`; the full subcategory of `Over X` on these coverings.
Original citation: Milne, Lectures on Étale Cohomology, p. 25.
See more: Lenstra, Galois theory for schemes (The topological fundamental group).
Catalogue: nt-con-the-category-of-finite-covering-spaces-and-its-fibre-functor. -/
abbrev FiniteComponentCovering (B : TopCat.{u}) :=
  ObjectProperty.FullSubcategory fun Y : Over B ↦
    IsCoveringMap Y.hom ∧ Finite (ConnectedComponents Y.left)

/-- The fibre functor `F : Cov(X) → Sets`, `(ψ : Y → X) ↦ ψ⁻¹(x)`.
Original citation: Milne, Lectures on Étale Cohomology, p. 25.
See more: Lenstra, Galois theory for schemes (The topological fundamental group).
Catalogue: nt-con-the-category-of-finite-covering-spaces-and-its-fibre-functor. -/
def FiniteComponentCovering.fibre {B : TopCat.{u}} (b : B) :
    FiniteComponentCovering B ⥤ Type u where
  obj Y := {e : Y.obj.left // Y.obj.hom e = b}
  map f := ↾fun e ↦ ⟨f.hom.left e.1, by
    rw [← ConcreteCategory.comp_apply, Over.w]; exact e.2⟩

/-- Poonen's `FCovers_X`, the finite covering spaces of `B`: covering maps with finite fibres, and
maps over `B`.
Original citation: Poonen, Rational Points on Varieties, p. 77.
See more: Lenstra, Galois theory for schemes, Introduction and 3.7.
Catalogue: nt-con-category-of-covers-with-finite-fibers.
Catalogue: nt-con-category-of-finite-tale-covers-of-the-analytic-space-x-an. -/
abbrev FiniteCovering (B : TopCat.{u}) :=
  ObjectProperty.FullSubcategory fun Y : Over B ↦
    IsCoveringMap Y.hom ∧ ∀ b : B, Finite (Y.hom ⁻¹' {b})

end TopCat
