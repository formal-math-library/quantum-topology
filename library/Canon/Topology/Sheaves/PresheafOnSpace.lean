import Mathlib.Topology.Sheaves.Presheaf

/-!
# Presheaves on a topological space

A presheaf on a topological space `X` with values in a category `C` is a contravariant functor
from the open subsets of `X`, ordered by inclusion, to `C`. This is Mathlib's `TopCat.Presheaf`
for the bundled space `TopCat.of X`.
-/

universe w v u

open CategoryTheory Opposite

namespace TopologicalSpace

/-- A presheaf on the topological space `X` with values in the category `C`: a functor to `C`
from the opposite of the category of open subsets of `X`, in which there is one morphism `V ⟶ U`
exactly when `V ⊆ U`. With `C` the category of sets, it gives a set of sections over every open
subset and a restriction map along every inclusion of open subsets, the restriction along
`U ⊆ U` being the identity and restrictions being compatible with composition. With `C` the
category of abelian groups (rings, modules), the sections over each open subset form an abelian
group (ring, module) and each restriction map is a homomorphism.

See more: Stacks Project, Tag 006N; Sharifi, Homological Algebra, Definition 2.3.5; Freed, Bordism: old
and new, 21.1
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p.91.
See more: Stacks Project, Tag 006N; Sharifi, Homological Algebra, Definition 2.3.5; Freed, Bordism: old
and new, 21.1 -/
abbrev Presheaf (C : Type u) [Category.{v} C] (X : Type w) [TopologicalSpace X] :
    Type max u v w :=
  (Opens X)ᵒᵖ ⥤ C

end TopologicalSpace
