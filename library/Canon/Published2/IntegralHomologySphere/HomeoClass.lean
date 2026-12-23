/-
The class of an integral homology 3-sphere up to orientation-preserving homeomorphism.
-/
import Canon.HomologySphere.HomeoClass

/-!
# The class of an integral homology sphere

Invariants of integral homology 3-spheres are functions on the set `ℳ` of their classes up to
orientation-preserving homeomorphism, `HomologySphere.HomeoClass`. An invariant gives a function of
the homology spheres themselves by composition with the quotient map of this file, which sends a
homology sphere to its class.

## Main definition

* `Published2.IntegralHomologySphere.toHomeoClass`: the quotient map.
-/

open scoped Manifold

namespace Published2.IntegralHomologySphere

/-- The **quotient map** from the oriented integral homology 3-spheres to the set `ℳ` of their
classes: it sends a homology sphere `M` to its class `[M]`, and two homology spheres have the same
class exactly when some orientation-preserving homeomorphism carries one onto the other.

See more: ohtsuki-problems-invariants p.145 ; habiro-unified-wrt p.60
Convention: an integral homology sphere is a smooth closed oriented 3-manifold with the integral homology of the 3-sphere; the homeomorphisms need not be smooth. -/
def toHomeoClass (M : {M : BordismB.ClosedOrientedManifold 3 //
    Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier}) : HomologySphere.HomeoClass :=
  HomologySphere.HomeoClass.mk M.1 M.2

end Published2.IntegralHomologySphere
