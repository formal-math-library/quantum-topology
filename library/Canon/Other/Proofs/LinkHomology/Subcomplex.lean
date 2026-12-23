import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Order.SupIndep

/-!
# Subcomplexes of a graded module with a differential

The Khovanov complex of a diagram is one free module with a differential and a grading by
submodules. A subcomplex of such a complex is a submodule that the differential maps into itself
and that is the sum of its graded pieces.
-/

namespace Canon.LinkHomology

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- A subcomplex of a complex with total module `M`, differential `d` and graded pieces `C`: the
differential squares to zero, `M` is the direct sum of the pieces, `d` maps each piece into one
piece, and the submodule is mapped by `d` into itself and is the sum of its intersections with the
pieces.


-/
structure IsSubcomplex {κ : Type*} (d : M →ₗ[R] M) (C : κ → Submodule R M) (X : Submodule R M) :
    Prop where
  /-- The differential squares to zero. -/
  comp_self : d ∘ₗ d = 0
  /-- The pieces are independent. -/
  iSupIndep_pieces : iSupIndep C
  /-- The pieces span the module. -/
  iSup_pieces : ⨆ i, C i = ⊤
  /-- The differential has a degree. -/
  exists_degree : ∃ s : κ → κ, ∀ i, (C i).map d ≤ C (s i)
  /-- The differential maps the submodule into itself. -/
  map_le : X.map d ≤ X
  /-- The submodule is homogeneous. -/
  iSup_inf_eq : ⨆ i, X ⊓ C i = X

/-- A subcomplex is acyclic if it has no homology: its cycles are exactly the differentials of
its elements.


-/
def IsAcyclicSubcomplex (d : M →ₗ[R] M) (X : Submodule R M) : Prop :=
  X ⊓ LinearMap.ker d = X.map d

end Canon.LinkHomology
