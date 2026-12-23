import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Integral singular homology of a space

Mathlib's singular homology functor, evaluated at the coefficient group `ℤ`, as a function of a
plain topological space, together with the homomorphism induced by a continuous map. The Betti
numbers are the dimensions of the same functor at a field, possibly infinite.
-/

noncomputable section

open CategoryTheory AlgebraicTopology

namespace Canon

/-- The `n`-th singular homology group `Hₙ(X; ℤ)` of a space `X`: Mathlib's
`AlgebraicTopology.singularHomologyFunctor` at the coefficient module `ℤ`.

-/
def singularHomology (n : ℕ) (X : Type) [TopologicalSpace X] : ModuleCat.{0} ℤ :=
  ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)

/-- The homomorphism `f_* : Hₙ(X; ℤ) →+ Hₙ(Y; ℤ)` induced by a continuous map `f : X → Y`.

-/
def singularHomologyMap (n : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) : singularHomology n X →+ singularHomology n Y :=
  (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).map
    (TopCat.ofHom f)).hom.toAddMonoidHom

/-- The `n`-th Betti number of `X` over a field `k`: the dimension over `k` of `Hₙ(X; k)`, a
natural number or `⊤`.


-/
def bettiNumber (k : Type) [Field k] (n : ℕ) (X : Type) [TopologicalSpace X] : ℕ∞ :=
  Cardinal.toENat (Module.rank k
    (((singularHomologyFunctor (ModuleCat.{0} k) n).obj (ModuleCat.of k k)).obj (TopCat.of X)))

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] {n : ℕ}

/-- The identity map induces the identity on homology. -/
@[simp]
lemma singularHomologyMap_id (a : singularHomology n X) :
    singularHomologyMap n (ContinuousMap.id X) a = a := by
  simp [singularHomologyMap, singularHomology]
  rfl

/-- The map induced on homology is functorial. -/
lemma singularHomologyMap_comp (g : C(Y, Z)) (f : C(X, Y)) (a : singularHomology n X) :
    singularHomologyMap n (g.comp f) a =
      singularHomologyMap n g (singularHomologyMap n f a) := by
  simp [singularHomologyMap, singularHomology]
  rfl

end Canon

end
