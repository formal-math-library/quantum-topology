import Canon.AlgebraicTopology.InstantonFloer.Singular.KnotHomology
import Canon.Topology.Knot.Khovanov.Cube
import Canon.Geometry.Manifold.Bordism.DisjointUnion
import Canon.AlgebraicTopology.TQFT.HilbertSpaceCat
import Canon.RingTheory.Frobenius.Basic
import Mathlib.Algebra.Algebra.Prod
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Homology.HomotopyCategory.Shift
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Covering.Basic
import Canon.Topology.Knot.Khovanov.TemperleyLieb.Flat
import Canon.Topology.Knot.Khovanov.Cobordism.Corners
import Canon.Topology.Knot.Khovanov.Diagram
import Canon.Topology.Knot.Khovanov.Adequate.Diagram
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Data.Int.ConditionallyCompleteOrder

open Set

namespace Khovanov

variable {α : Type*}

/-- A printed monomial `a^m_r` of the tables of `Kh′(L)`: the coefficient `a` (underlined when
negative), the `t`-exponent `r` (subscript) and the `q`-exponent `m` (superscript).
See more: Bar-Natan, On Khovanov's categorification of the Jones polynomial, §4.3, p.358 (prose).
Catalogue: qt-not-compressed-monomial-notation-for-kh-l-in-the-knot-tables. -/
structure TableMonomial where
  /-- The coefficient `a`. -/
  coeff : ℤ
  /-- The exponent `r` of `t`. -/
  tExp : ℤ
  /-- The exponent `m` of `q`. -/
  qExp : ℤ

/-- The monomial `a t^r q^m ∈ ℤ[t^±, q^±]` printed as `a^m_r`, `t^r q^m` being `single (r, m) 1`.
See more: Bar-Natan, On Khovanov's categorification of the Jones polynomial, §4.3, p.358 (prose).
Catalogue: qt-not-compressed-monomial-notation-for-kh-l-in-the-knot-tables. -/
noncomputable def TableMonomial.toPolynomial (x : TableMonomial) : AddMonoidAlgebra ℤ (ℤ × ℤ) :=
  AddMonoidAlgebra.single (x.tExp, x.qExp) x.coeff

/-- A printed table entry, monomials juxtaposed with the `+` signs suppressed, decompressed: the
sum of its monomials.
See more: Bar-Natan, On Khovanov's categorification of the Jones polynomial, §4.3, p.358 (prose).
Catalogue: qt-not-compressed-monomial-notation-for-kh-l-in-the-knot-tables. -/
noncomputable def TableMonomial.decompress (l : List TableMonomial) :
    AddMonoidAlgebra ℤ (ℤ × ℤ) :=
  (l.map TableMonomial.toPolynomial).sum

end Khovanov
