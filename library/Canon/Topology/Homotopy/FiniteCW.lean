/-
The category of finite based CW-spaces.
-/
import Canon.Topology.Homotopy.Basic
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.Topology.CWComplex.Classical.Finite

/-!
# The category of finite based CW-spaces

A based space is a *finite based CW-space* when its underlying space can be given the structure
of a CW complex with finitely many cells.  The structure is not chosen: only its existence is
asked.  The finite based CW-spaces and all based continuous maps between them form a category,
a full subcategory of the category of based spaces.

## Main definitions

* `PointedTopCat.IsFiniteCW X`: the underlying space of the based space `X` admits a finite CW
  structure.
* `PointedTopCat.FiniteCW`: the category of finite based CW-spaces.
-/

universe u

open CategoryTheory Topology

namespace PointedTopCat

/-- The underlying space of the based space `X` can be given the structure of a finite CW
complex: it is a Hausdorff space, and there is a CW structure on the whole space (Mathlib's
`Topology.CWComplex` on the set of all its points) that has finitely many cells
(`Topology.RelCWComplex.Finite`).  Only the existence of such a structure is asked, and the
base point plays no role. -/
def IsFiniteCW : ObjectProperty PointedTopCat.{u} := fun X =>
  ∃ (_ : T2Space X.right) (_ : CWComplex (Set.univ : Set X.right)),
    RelCWComplex.Finite (Set.univ : Set X.right)

/-- The category `CW` of **finite based CW-spaces**.  Its objects are the based topological
spaces `(X, x₀)` whose underlying space `X` can be given the structure of a finite CW complex,
that is of a CW complex with finitely many cells; the structure is not part of the object, only
its existence is required.  Its morphisms are all based continuous maps.  So `CW` is the full
subcategory, on these objects, of the category of based topological spaces.

See more: schwede-symmetric-spectra p.148
See more: schwede-symmetric-spectra p.148
Convention: a based space is an object of `PointedTopCat`, a topological space under the one-point space, and a based map is a morphism there; a CW structure on a space is Mathlib's `Topology.CWComplex` on the set of all its points, together with the Hausdorff property, which Mathlib's structure does not include. -/
abbrev FiniteCW : Type (u + 1) :=
  IsFiniteCW.{u}.FullSubcategory

end PointedTopCat
