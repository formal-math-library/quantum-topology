/-
Incompressible vertical tori in Seifert fibred 3-manifolds.
-/
import Canon.Manifold3.Incompressible
import Canon.Manifold3.TwoSided
import Canon.Published3.Seifert.Base
import Canon.Published3.Seifert.VerticalTorus

/-!
# Incompressible vertical tori

An incompressible surface in a Seifert fibred 3-manifold can be moved by an isotopy until it is
either transverse to the fibres or vertical, a union of fibres.  The vertical tori are the preimages
of the simple closed curves of the base that miss the cone points.

## Main definitions

* `Published3.Seifert.IsIncompressibleVerticalTorus S T`: the set `T` is an incompressible torus
  that is a union of regular fibres of `S`.
-/

namespace Published3.Seifert

variable {M : Type*} [TopologicalSpace M]

/-- The subset `T` of a Seifert fibred 3-manifold is an **incompressible vertical torus**: a
two-sided torus, injective on fundamental groups, that is a union of regular fibres.

See more: cfw-positivity-universal-pairing p.23
Convention: incompressible is read as injective on fundamental groups, which by the loop theorem is the same for two-sided tori; a torus that is a union of fibres contains no exceptional fibre, so that the fibres are asked to be regular excludes nothing. -/
def IsIncompressibleVerticalTorus (S : Manifold3.SeifertFibration M) (T : Set M) : Prop :=
  Nonempty (T ≃ₜ Circle × Circle) ∧ Manifold3.IsTwoSided T ∧ Manifold3.IsPi1Injective T ∧
    IsVertical S T ∧ ∀ x ∈ T, Quotient.mk S.fibres x ∈ regularPoints S

end Published3.Seifert
