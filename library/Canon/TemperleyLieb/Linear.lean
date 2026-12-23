/-
The linear Temperley–Lieb category: formal combinations of crossingless diagrams with Laurent
polynomial coefficients, a circle being worth `q + q⁻¹`.
-/
import Canon.TemperleyLieb.Compose
import Canon.Lemmas.TemperleyLieb.ComposeLaws
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-!
# The linear Temperley–Lieb category

The category `LTL` whose objects are the natural numbers and whose morphisms from `n` to `m` are
the formal combinations, with coefficients in the Laurent polynomials `ℤ[q, q⁻¹]`, of the
crossingless diagrams with `2 n` points on the bottom and `2 m` points on the top. Two diagrams
are composed by stacking them and taking out each circle for a factor `q + q⁻¹`.

* `TemperleyLiebB.LTL`: the category.
* `TemperleyLiebB.LTL.obj n`: the natural number `n` as an object of it.
* `TemperleyLiebB.LTL.basis n m`: the diagrams as a basis of its morphisms from `n` to `m`.
-/

namespace TemperleyLiebB

open CategoryTheory

open scoped LaurentPolynomial

/-- The linear Temperley–Lieb category `LTL`. Its objects are the natural numbers. A morphism
from `n` to `m` is a formal combination, with coefficients in the ring `ℤ[q, q⁻¹]` of Laurent
polynomials, of crossingless diagrams with `2 n` points on the bottom and `2 m` points on the
top. Composition is bilinear; on two diagrams it stacks the second on top of the first and
replaces each circle that appears by the factor `q + q⁻¹`. The identity of `n` is the diagram of
`2 n` vertical strands.

See more: khovanov-functor-valued-tangles p.12
Convention: a flat tangle without circles is recorded, up to isotopy, by the pairing of its end points, a `TemperleyLiebB.Diagram`; these diagrams stand for the source's base points `B_n^m`, the diagram of a stacked pair for its image under the circle removal `rm`, and `q` is the variable `T` of `LaurentPolynomial ℤ`. -/
noncomputable def LTL : Cat.{0, 0} :=
  @Cat.of ℕ
    { Hom := fun n m => Diagram (2 * n) (2 * m) →₀ ℤ[T;T⁻¹]
      id := fun n => Finsupp.single (Diagram.id (2 * n)) 1
      comp := fun f g => compose (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) f g
      id_comp := fun f => compose_id_left _ f
      comp_id := fun f => compose_id_right _ f
      assoc := fun f g h => compose_assoc _ f g h }

/-- The natural number `n` as an object of the linear Temperley–Lieb category. -/
def LTL.obj (n : ℕ) : LTL :=
  n

noncomputable instance : Preadditive LTL where
  homGroup := fun (_ _ : ℕ) => Finsupp.instAddCommGroup
  add_comp := fun (_ _ _ : ℕ) f f' g => (compose _).map_add₂ f f' g
  comp_add := fun (_ _ _ : ℕ) f g g' => (compose _ f).map_add g g'

noncomputable instance : Linear ℤ[T;T⁻¹] LTL where
  homModule := fun (_ _ : ℕ) => Finsupp.module _ _
  smul_comp := fun (_ _ _ : ℕ) r f g => (compose _).map_smul₂ r f g
  comp_smul := fun (_ _ _ : ℕ) f r g => (compose _ f).map_smul r g

/-- The crossingless diagrams with `2 n` points on the bottom and `2 m` points on the top, as a
basis of the morphisms from `n` to `m` of the linear Temperley–Lieb category. -/
noncomputable def LTL.basis (n m : ℕ) :
    Module.Basis (Diagram (2 * n) (2 * m)) ℤ[T;T⁻¹] (LTL.obj n ⟶ LTL.obj m) :=
  Finsupp.basisSingleOne

end TemperleyLiebB
