/-
Isomorphisms of oriented bordisms.
-/
import Canon.Lemmas.Bordism.Oriented.TwoClassCalculus

/-!
# Isomorphisms of bordisms

Two bordisms from `M` to `N` are isomorphic when an orientation-preserving diffeomorphism between
them respects the identifications of the two ends.  The isomorphisms compose, and the morphisms of
the bordism category are the isomorphism classes.

## Main definition

* `Published2.Bordism.Iso S T`: the isomorphisms from the bordism `S` to the bordism `T`.
-/

namespace Published2.Bordism

open BordismB

/-- An **isomorphism of bordisms** from `S` to `T`, both from `M` to `N`: an orientation-preserving
diffeomorphism of the manifold of `S` onto the manifold of `T` which is the identity of `M` and of
`N` on the two ends.  Since a bordism carries collars of its ends, the diffeomorphism takes the
collars of `S` to those of `T` near the boundary.

See more: carqueville-runkel-introductory-lectures-tqft p.9
See more: kock-frobenius-algebras-2d-tqft-notes p.8
Convention: bordisms carry collars (Remark 2.2 of the first source, first way), so the commuting diagram (2.16) is asked of the collars, where the half-line coordinate is small, as for `BordismB.Equiv`. -/
def Iso {m : ℕ} {M N : ClosedOrientedManifold m} (S T : BordismB M N) : Type :=
  CollarDiffeo S T

end Published2.Bordism
