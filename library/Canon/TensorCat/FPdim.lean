/-
Frobenius–Perron dimensions of objects and of a fusion category.
-/
import Canon.RingTheory.FrobeniusPerronDim
import Canon.TensorCat.Grothendieck
import Canon.TensorCat.Simples
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Frobenius–Perron dimensions in a tensor category

* `TensorCat.FPdim X : ℝ`: the Frobenius–Perron dimension of an object `X`, read off from
  the class of `X` in the Grothendieck ring.
* `TensorCat.FPdimCat k C : ℝ`: the Frobenius–Perron dimension of a fusion category `C` whose
  ground field `k` is algebraically closed: the squares of the Frobenius–Perron dimensions of
  its simple objects, one for each isomorphism class, added up.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

section Object

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [MonoidalCategory C]

/-- The **Frobenius–Perron dimension** `FPdim(X)` of an object `X` of a tensor category: the
largest non-negative real eigenvalue of left multiplication by the class `[X]` on the
Grothendieck ring, tensored with `ℝ`.

The sources take a fusion category, or a tensor category with finitely many simple objects,
whose Grothendieck ring is a transitive unital `ℤ₊`-ring of finite rank, define `FPdim` on the
classes of simple objects by this eigenvalue, the largest real eigenvalue of the fusion
matrix, and extend it additively.  There the extension has the same value on the class of
every object: the class has non-negative coordinates, and for such elements the
Frobenius–Perron dimension is the largest non-negative eigenvalue of the matrix of left
multiplication.  Here the eigenvalue is taken for every object of every monoidal category
with zero morphisms, with the value `0` when left multiplication by `[X]` has no
non-negative eigenvalue or unboundedly large ones.

Convention: the value is the supremum of the non-negative real eigenvalues, for the class of any object of any monoidal category with zero morphisms, and `0` if there are none or they are unbounded; in a fusion category it extends additively the largest real eigenvalue of the fusion matrix of a simple object.

See more: rowell-wang-math-tqc p.13
See more: egno-tensor-categories p.89
See more: egno-tensor-categories p.70 -/
noncomputable def FPdim (X : C) : ℝ :=
  ZPlusRingB.perronEigenvalue (GrothendieckRing.mk X)

end Object

/-- The **Frobenius–Perron dimension** `FPdim(C)` of a fusion category `C` over an
algebraically closed field `k`: the sum of `FPdim(X)²` over the isomorphism classes of simple
objects `X` of `C`.

The Frobenius–Perron dimension of an object depends only on its isomorphism class, so the
sum does not depend on the representatives.  It is the Frobenius–Perron dimension of the
Grothendieck ring with its basis of simple classes, a fusion ring.

Convention: the category is a fusion category over an algebraically closed field (hypotheses `IsAlgClosed k`, `IsFusion k C`): it has finitely many classes of simple objects, so the sum is finite and no default value of `finsum` is reached.

See more: rowell-wang-math-tqc p.13
See more: egno-tensor-categories p.72 -/
noncomputable def FPdimCat (k : Type w) [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [IsFusion k C] : ℝ :=
  ∑ᶠ a : SimpleClass C, FPdim a.out ^ 2

end TensorCat
