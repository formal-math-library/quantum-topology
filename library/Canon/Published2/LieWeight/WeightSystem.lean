import Canon.Lemmas.Links2.LieWeight.Descent
import Canon.Jacobi.LineSpace
import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic

/-!
# The weight systems of a metrized Lie algebra

The tensor of a Jacobi diagram in a metrized Lie algebra `g` gives an element of the universal
enveloping algebra `U(g)` when its factors are multiplied there, and an element of the symmetric
algebra `S(g)` when the order of the factors is forgotten.  The first respects the relations of the
diagrams on a directed line, the second those of the diagrams with free legs.

## Main definitions

* `Published2.LieWeight.universal B hs hi b hb`: the weight system with values in `U(g)`.
* `Published2.LieWeight.symmetric B hs hi b hb`: the weight system with values in `S(g)`.
-/

noncomputable section

namespace Published2.LieWeight

open Jacobi

variable {R g : Type*} [CommRing R] [LieRing g] [LieAlgebra R g] {ι : Type*} [Fintype ι]
  [DecidableEq ι] (B : LinearMap.BilinForm R g) (hs : B.IsSymm) (hi : B.lieInvariant g)
  (b : Module.Basis ι R g) (hb : IsUnit (LinearMap.BilinForm.toMatrix b B).det)

/-- The **universal weight system** `φ_g` of a Lie algebra `g` with a metric `B`, a symmetric and
invariant form whose matrix in a basis is invertible: the linear map from the Jacobi diagrams on a
directed line, modulo AS, IHX and STU, to the universal enveloping algebra `U(g)`.  The class of a
diagram `D` goes to the image of its tensor `T_g(D)`: the factors at the legs are multiplied in the
order of the line.

See more: cdm-vassiliev-book p.182
See more: cdm-vassiliev-book p.183
See more: bar-natan-le-thurston-wheels p.9
Convention: a closed diagram is first cut at a base point of its circle; over any commutative ring, for a Lie algebra with a finite basis b, on which the map does not depend. -/
def universal : LineSpace R →ₗ[R] UniversalEnvelopingAlgebra R g :=
  have hm := isMetrized_ofLieAlgebra hs hi hb
  TangleSpace.lift (fun D => UniversalEnvelopingAlgebra.mkAlgHom R g (tensor B b D))
    (fun _ _ h => map_tensor_iso _ hm hb h)
    (fun D v _ _ h => map_tensor_swapSlots _ hm hb D v h)
    (fun D _ _ hD h => map_tensor_ihx _ hm hb D hD h)
    (fun D _ _ _ _ _ hpq _ hl => map_tensor_fuse _ hm hb mkAlgHom_lie D hpq hl)
    (fun _ _ _ hs _ => absurd hs (by simp))

/-- The **weight system of open diagrams** `ρ_g` of a Lie algebra `g` with a metric `B`, a symmetric
and invariant form whose matrix in a basis is invertible: the linear map from the Jacobi diagrams
with free legs, modulo AS and IHX, to the symmetric algebra `S(g)`.  The class of a diagram `D` goes
to the image of its tensor `T_g(D)`, for any order of the legs.

See more: cdm-vassiliev-book p.192
See more: standard textbooks
See more: bar-natan-le-thurston-wheels p.9
Convention: over any commutative ring, for a Lie algebra with a finite basis b, on which the map does not depend. -/
def symmetric : OpenSpace R →ₗ[R] SymmetricAlgebra R g :=
  have hm := isMetrized_ofLieAlgebra hs hi hb
  TangleSpace.lift (fun D => SymmetricAlgebra.algHom R g (tensor B b D))
    (fun _ _ h => map_tensor_iso_of_commute _ hm hb (fun _ _ => Commute.all _ _) h)
    (fun D v _ _ h => map_tensor_swapSlots _ hm hb D v h)
    (fun D _ _ hD h => map_tensor_ihx _ hm hb D hD h)
    (fun _ _ _ _ _ _ _ hs _ => absurd hs (by simp))
    (fun _ _ _ hs _ => absurd hs (by simp))

end Published2.LieWeight

end
