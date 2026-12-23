import Canon.Other.Proofs.Manifold.DehnFilling
import Canon.Other.Proofs.Manifold.DehnSurgeryCoefficient
import Canon.Other.Proofs.Manifold.Hyperbolic.Volume
import Canon.Other.Proofs.Manifold.Topological
import Canon.Other.Proofs.Manifold.TopologicalOrientation

/-!
# Hyperbolic manifolds with torus cusps and their fillings

A hyperbolic manifold with cusps is handled through a compact manifold with boundary of which it
is the interior. The boundary tori are the cusp cross-sections, and Dehn surgery coefficients say
how they are filled.
-/

noncomputable section

open Topology

namespace Canon

variable {ι M : Type*} [TopologicalSpace M]

/-- `M` is a compact manifold whose boundary is the disjoint union of the parametrised tori
`e i`, and its interior carries a complete hyperbolic structure of finite volume: the interior is
a hyperbolic manifold with one torus cusp for each `i` and no other end.

-/
structure HasTorusCusps [Finite ι] (M : Type*) [TopologicalSpace M] (e : ι → Torus → M) : Prop where
  isManifold : IsTopologicalManifoldWithBoundary 3 M
  compactSpace : CompactSpace M
  isEmbedding : ∀ i, IsEmbedding (e i)
  disjoint : Pairwise fun i j => Disjoint (Set.range (e i)) (Set.range (e j))
  iUnion_range : ⋃ i, Set.range (e i) = manifoldBoundary 3 M
  finiteVolume : IsFiniteVolumeHyperbolicThreeManifold (manifoldInterior 3 M)

/-- `M` is an orientable compact manifold whose interior is hyperbolic of finite volume and whose
boundary is made up of the parametrised tori `e i`: the interior is an orientable finite-volume
hyperbolic manifold with one torus cusp for each `i` and no other end.

-/
structure IsCuspedHyperbolicManifold [Finite ι] (M : Type*) [TopologicalSpace M]
    (e : ι → Torus → M) : Prop extends HasTorusCusps M e where
  isOrientable : IsOrientableManifold 3 M

/-- The space `N` is the Dehn filling of `M` by primitive coefficients: those tori `e i` whose
coefficient `d i` is a pair `(a, b)` of relatively prime integers are filled along the slope
`a · meridian + b · longitude`, and those whose coefficient is `∞` are left unfilled.

-/
def IsDehnFillingWithPrimitiveCoefficients [Finite ι] (e : ι → Torus → M)
    (d : ι → PrimitiveSurgeryCoefficient) (N : Type*) [TopologicalSpace N] : Prop :=
  IsDehnFilling (ι := {i : ι // (d i).isSome}) (fun i => e i.1)
    (fun i => Slope.ofCoprime _ _ ((d i.1).get i.2).2) N

end Canon
