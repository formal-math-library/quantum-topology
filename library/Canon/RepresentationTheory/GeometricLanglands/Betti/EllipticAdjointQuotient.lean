import Canon.AlgebraicGeometry.EllipticCurve.ModuliStack
import Canon.ClassicalLanglands.BunSemistable
import Canon.MainEquivalence.BorelDegree

/-!
# The elliptic adjoint quotient

Semistable bundles of degree zero on an elliptic curve, under a reductive group `G`, form the
elliptic analogue of the adjoint quotients of the Lie algebra and of the group `G`.

## Main definitions

* `ComplementaryLemmas.IsOfDegreeZero P a`: families of bundles of degree zero in `π₁(G)`.
* `ComplementaryLemmas.ellipticAdjointQuotient P E`: semistable bundles of degree zero on `E`.
-/

universe u

open AlgebraicGeometry CategoryTheory ClassicalLanglands HopfAlgebra MonoidalCategory Opposite

noncomputable section

namespace ComplementaryLemmas

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (P : BorelTorus k H Λ)

/-- A family of `G`-bundles on the curve `C` has *degree zero* if each of its members, over an
algebraically closed field `K`, has degree zero in `π₁(G)`, the cocharacters of the torus modulo the
coroots: the member has a reduction to the Borel subgroup whose degree is a sum of coroots. -/
def IsOfDegreeZero {C : Over (Spec (.of k))} (a : Bun C P.ambientGroup) : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra k K]
    (s : (algSpec (.of k)).obj (op (.of k K)) ⟶ a.base)
    (E : SchemeTorsor P.ambientGroup (C ⊗ (algSpec (.of k)).obj (op (.of k K)))),
    Nonempty (SchemeTorsor.MapOver (C ◁ s) E a.torsor) →
      ∃ d ∈ AddSubgroup.closure P.positiveCoroots, MainEquivalence.HasBorelDegree P ⟨.of k K, E⟩ d

/-- The elliptic adjoint quotient `G_E = Bun_G(E)_{0,ss}`: the families of semistable `G`-bundles of
degree zero on an elliptic curve `E`.
See more: ben-zvi-nadler-betti, §4.8, unnumbered.
Catalogue: rt-def-elliptic-adjoint-quotient. -/
def ellipticAdjointQuotient (E : EllipticCurve (.of k)) :
    ObjectProperty (Bun E.obj.right P.ambientGroup) :=
  fun a => a.IsSemistable ∧ IsOfDegreeZero P a

end ComplementaryLemmas
