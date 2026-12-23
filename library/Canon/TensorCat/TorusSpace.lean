/-
The Hilbert space of the torus in a modular theory of anyons.
-/
import Canon.TensorCat.Simples
import Canon.TensorCat.Unitary
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The Hilbert space of the torus

A modular theory of anyons, a unitary braided fusion category with non-degenerate braiding,
assigns to the torus the complex Hilbert space with one basis vector for each label, that is,
for each isomorphism class of simple objects.  The basis of the labels belongs to the choice of
a circle on the torus; the S-matrix carries it to the basis of another circle.

* `TensorCat.torusSpace C`: the Hilbert space of the torus of a unitary modular category `C`,
  the complex Euclidean space on the set of isomorphism classes of simple objects of `C`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe v u

/-- The Hilbert space of the torus in a modular theory of anyons, a unitary modular category
`C`: the space `ℂ^M` of complex functions on the finite set `M = O(C)` of labels, the
isomorphism classes of simple objects of `C`, as a complex Euclidean space.  It is a Hilbert
space in which the functions equal to `1` at one label and `0` at the other labels, the basis
vectors of the labels, form an orthonormal basis.

See more: kitaev-anyons p.88
See more: kitaev-anyons p.88
Convention: the set `M` of labels is `SimpleClass C`, which is finite because `C` is a fusion category; the norm and the inner product of `ℂ^M` are those of `EuclideanSpace`, for any enumeration of the labels. -/
def torusSpace (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [BraidedCategory C] [IsFusion ℂ C] [DaggerCategory C] [IsUnitaryModular C] : Type u :=
  EuclideanSpace ℂ (SimpleClass C)

namespace torusSpace

variable (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [IsFusion ℂ C] [DaggerCategory C] [IsUnitaryModular C]

noncomputable instance instAddCommGroup : AddCommGroup (torusSpace C) := by
  delta torusSpace; infer_instance

noncomputable instance instModule : Module ℂ (torusSpace C) := by
  delta torusSpace; infer_instance

noncomputable instance instNormedAddCommGroup [Fintype (SimpleClass C)] :
    NormedAddCommGroup (torusSpace C) := by
  delta torusSpace; infer_instance

noncomputable instance instInnerProductSpace [Fintype (SimpleClass C)] :
    InnerProductSpace ℂ (torusSpace C) := by
  delta torusSpace; infer_instance

end torusSpace

end TensorCat
