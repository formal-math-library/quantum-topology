import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Analysis.Complex.Circle

/-!
# Isotopies in the topological category

Isotopy of homeomorphisms and two equivalence relations on subsets of a space: ambient isotopy,
and equivalence by a homeomorphism of the space.
-/

noncomputable section

open scoped unitInterval

namespace Canon

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Two homeomorphisms `f` and `g` are isotopic when a level-preserving homeomorphism of the
cylinders `I × X` and `I × Y` restricts to `f` at time `0` and to `g` at time `1`; its slices are
then a continuous family of homeomorphisms joining `f` to `g`.

-/
def AreIsotopic (f g : X ≃ₜ Y) : Prop :=
  ∃ F : I × X ≃ₜ I × Y,
    (∀ p, (F p).1 = p.1) ∧ (∀ x, F (0, x) = (0, f x)) ∧ ∀ x, F (1, x) = (1, g x)

/-- Two subsets of a space are ambient isotopic when some homeomorphism isotopic to the identity
carries the first onto the second.

-/
def AreAmbientIsotopic (A B : Set X) : Prop :=
  ∃ h : X ≃ₜ X, AreIsotopic (Homeomorph.refl X) h ∧ h '' A = B

/-- Two subsets of a space are equivalent, also called coarsely equivalent, when some
homeomorphism of the space carries the first onto the second.

-/
def AreHomeoEquivalent (A B : Set X) : Prop :=
  ∃ h : X ≃ₜ X, h '' A = B

/-- Two parametrised knots `γ` and `γ'` are ambient isotopic when the end `h` of an isotopy of the
space that starts at the identity satisfies `h ∘ γ = γ'`.

-/
def AreAmbientIsotopicParametrized (γ γ' : Circle → X) : Prop :=
  ∃ h : X ≃ₜ X, AreIsotopic (Homeomorph.refl X) h ∧ ∀ z, h (γ z) = γ' z

/-- Two oriented knots, each given by a parametrisation, are ambient isotopic when they are the
classes of ambient isotopic parametrised knots: an oriented knot is a parametrised one up to an
orientation-preserving change of the parameter.

-/
def AreAmbientIsotopicOriented (γ γ' : Circle → X) : Prop :=
  ∃ φ : Circle ≃ₜ Circle, AreIsotopic (Homeomorph.refl Circle) φ ∧
    AreAmbientIsotopicParametrized γ (γ' ∘ φ)

end Canon
