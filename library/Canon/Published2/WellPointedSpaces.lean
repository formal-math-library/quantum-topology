import Canon.Published2.Cofibration
import Canon.Topology.Category.CompactlyGenerated.Pointed
import Canon.Topology.Homotopy.Basic
import Mathlib.Topology.Compactness.CompactlyGeneratedSpace

/-!
# The category of well-pointed spaces

Reduced generalised homology theories are functors on the category of compactly generated spaces
with a nondegenerate base point, one whose inclusion has the homotopy extension property.

## Main definitions

* `Published2.WellPointedSpaces.isWellPointed`: the based spaces that belong to this category.
* `Published2.WellPointedSpaces.WellPointedTop`: the category.
-/

universe u

open CategoryTheory

namespace Published2.WellPointedSpaces

/-- A based space `(X, x₀)` is a **well-pointed compactly generated space** if `X` is a compactly
generated weak Hausdorff space and its base point is nondegenerate: the inclusion of the point `x₀`
in `X` is a cofibration.

Original citation: May, Ponto (2012), More Concise Algebraic Topology: Localization, Completion, and Model Categories, p.21.
See more: May–Sigurdsson, Parametrized Homotopy Theory, arXiv:math/0411656, Definition 5.3.1; Definition
1.1.1(iv); May, A Concise Course in Algebraic Topology; Miller, Lectures on Algebraic Topology,
Definition 44.2
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.149.
See more: May, A Concise Course in Algebraic Topology, Ch. 8 §3; Ch. 5 §1–2; May and Sigurdsson,
Parametrized Homotopy Theory, arXiv:math/0411656; Miller, Lectures on Algebraic Topology, Definition
44.2 -/
def isWellPointed : ObjectProperty PointedTopCat.{u} := fun X ↦
  CompactlyGeneratedSpace X.right ∧ WeakHausdorffSpace.{u} X.right ∧
    Cofibration.IsCofibration X.hom.hom

/-- The **category of well-pointed compactly generated spaces**: its objects are the compactly
generated weak Hausdorff spaces with a nondegenerate base point, and its morphisms are the
continuous maps that preserve base points.

Original citation: May, Ponto (2012), More Concise Algebraic Topology: Localization, Completion, and Model Categories, p.21.
See more: May–Sigurdsson, Parametrized Homotopy Theory, arXiv:math/0411656, Definition 5.3.1; Definition
1.1.1(iv); May, A Concise Course in Algebraic Topology; Miller, Lectures on Algebraic Topology,
Definition 44.2
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.149.
See more: May, A Concise Course in Algebraic Topology, Ch. 8 §3; Ch. 5 §1–2; May and Sigurdsson,
Parametrized Homotopy Theory, arXiv:math/0411656; Miller, Lectures on Algebraic Topology, Definition
44.2 -/
def WellPointedTop : Type (u + 1) :=
  isWellPointed.{u}.FullSubcategory
  deriving Category

end Published2.WellPointedSpaces
