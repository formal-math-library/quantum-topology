/-
The first homology of a space with a chosen self-homeomorphism, as a module over the Laurent
polynomials.
-/
import Canon.AlgebraicTopology.SingularChainComplex
import Canon.Topology.InfiniteCyclicCovering
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Group.Hom.Instances

/-!
# Homology as a module through a covering transformation

A homeomorphism `t` of a space `E` makes the singular homology `H₁(E; ℤ)` a module over
`Λ = ℤ[T;T⁻¹]`, the variable `T` acting as the map induced by `t`.  For an infinite cyclic
covering `p : E → X` with generating covering transformation `t` this is the Alexander module of
`X` and of the class in `H¹(X; ℤ)` that the covering belongs to.

## Main definitions

* `Homeomorph.homologyAut t`: the automorphism of `H₁(E; ℤ)` induced by `t`.
* `Homeomorph.homologyModule t`: the group `H₁(E; ℤ)`, as a module over the Laurent polynomials.
* `Homeomorph.DeckHomology t h`: this module for an infinite cyclic covering `h`.
-/

open CategoryTheory AlgebraicTopology
open scoped LaurentPolynomial

noncomputable section

namespace Homeomorph

variable {E : Type} [TopologicalSpace E]

/-- The automorphism of the first integral singular homology induced by a homeomorphism. -/
def homologyAut (t : E ≃ₜ E) :
    (Module.End ℤ ((singularChainComplexB ℤ E).homology 1))ˣ :=
  LinearMap.GeneralLinearGroup.ofLinearEquiv
    (((singularHomologyFunctor (ModuleCat ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).mapIso
      (TopCat.isoOfHomeo t)).toLinearEquiv

/-- The module over `ℤ[T;T⁻¹]` on `H₁(E; ℤ)` in which `T` acts as the map induced by the
homeomorphism `t`. -/
def homologyModule (t : E ≃ₜ E) : ModuleCat ℤ[T;T⁻¹] :=
  letI : Module ℤ[T;T⁻¹] ((singularChainComplexB ℤ E).homology 1) :=
    Module.compHom _ (AddMonoidAlgebra.lift ℤ
      (Module.End ℤ ((singularChainComplexB ℤ E).homology 1)) ℤ
      ((Units.coeHom _).comp (zpowersHom _ (homologyAut t)))).toRingHom
  ModuleCat.of ℤ[T;T⁻¹] ((singularChainComplexB ℤ E).homology 1)

/-- The Alexander module of an infinite cyclic covering `p : E → X`: the first integral singular
homology `H₁(E; ℤ)` of the total space, as a module over `ℤ[T;T⁻¹]` with `T` acting as the map
induced by the generating covering transformation `t`.

See more: friedl-powell-calculation-blanchfield-pairings p.2
See more: friedl-powell-calculation-blanchfield-pairings p.3
Convention: the primitive class is given through its infinite cyclic covering `p` and a generating transformation `t`, the choice between φ and −φ being that between `t` and its inverse; the base may be any space, and torsion is not assumed. -/
abbrev DeckHomology (t : E ≃ₜ E) {X : Type*} [TopologicalSpace X] {p : E → X}
    (_h : IsInfiniteCyclicCovering p t) : ModuleCat ℤ[T;T⁻¹] :=
  homologyModule t

end Homeomorph
