import Canon.Other.Proofs.LinkHomology.Spectrum.ReducedCohomology
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.UnitInterval

/-!
# Formal desuspensions of based spaces

A based space with an integer `d` stands for its suspension spectrum desuspended `d` times.
Two of them are stably equivalent when suitable suspensions of the spaces are homotopy
equivalent as based spaces, as in the Spanier–Whitehead category.
-/

noncomputable section

namespace Canon

namespace LinkHomology

open scoped unitInterval
open Set

/-- A based space `space` with an integer `shift`, read as the formal desuspension
`Σ^(-shift) Σ^∞ space` of its suspension spectrum.



-/
structure DesuspendedSpace where
  /-- The underlying space. -/
  space : Type
  topologicalSpace : TopologicalSpace space
  /-- The base point. -/
  base : space
  /-- How many times the suspension spectrum is desuspended. -/
  shift : ℤ

namespace DesuspendedSpace

instance (P : DesuspendedSpace) : TopologicalSpace P.space := P.topologicalSpace

/-- The degree `i` reduced cohomology of a formal desuspension by `d`: the degree `i + d`
reduced cohomology of the based space.

-/
def cohomology (P : DesuspendedSpace) (i : ℤ) : ModuleCat.{0} ℤ :=
  reducedCohomology P.space P.base (i + P.shift)

end DesuspendedSpace

/-- Identifies the points of `X × [0, 1]^N` with a boundary coordinate or over the base
point, and the extra point. -/
def suspensionRel (N : ℕ) (X : Type) (x₀ : X)
    (a b : (X × (Fin N → I)) ⊕ PUnit.{1}) : Prop :=
  ∃ z : X × (Fin N → I), a = .inl z ∧ b = .inr PUnit.unit ∧
    (z.1 = x₀ ∨ ∃ i, z.2 i = 0 ∨ z.2 i = 1)

/-- The iterated (`N`-fold) reduced suspension `X ∧ S^N` of a based space: `X × [0, 1]^N` with
`X × ∂[0, 1]^N ∪ {x₀} × [0, 1]^N` collapsed to the base point.



-/
def iteratedSuspension (N : ℕ) (X : Type) [TopologicalSpace X] (x₀ : X) : TopCat.{0} :=
  TopCat.of (Quot (suspensionRel N X x₀))

/-- The points of an iterated reduced suspension. -/
abbrev IteratedSuspension (N : ℕ) (X : Type) [TopologicalSpace X] (x₀ : X) : Type :=
  iteratedSuspension N X x₀

/-- The base point of an iterated reduced suspension. -/
def IteratedSuspension.base (N : ℕ) (X : Type) [TopologicalSpace X] (x₀ : X) : IteratedSuspension N
    X x₀ :=
  Quot.mk _ (.inr PUnit.unit)

/-- A homotopy equivalence of based spaces: based maps both ways whose composites are homotopic
to the identities through based maps.

-/
def AreBasedHomotopyEquivalent {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (x₀ : X) (y₀ : Y) : Prop :=
  ∃ (f : C(X, Y)) (g : C(Y, X)), f x₀ = y₀ ∧ g y₀ = x₀ ∧
    (g.comp f).HomotopicRel (ContinuousMap.id X) {x₀} ∧
    (f.comp g).HomotopicRel (ContinuousMap.id Y) {y₀}

/-- Two formal desuspensions `Σ^(-a) X` and `Σ^(-b) Y` are stably homotopy equivalent when for
some `m` their `m`-th suspensions are honest suspensions `Σ^N X` and `Σ^M Y`, where `N = m - a`
and `M = m - b`, and these are based homotopy equivalent.



-/
def AreStablyEquivalent (P Q : DesuspendedSpace) : Prop :=
  ∃ (m : ℤ) (N M : ℕ), (N : ℤ) = m - P.shift ∧ (M : ℤ) = m - Q.shift ∧
    AreBasedHomotopyEquivalent (IteratedSuspension.base N P.space P.base)
      (IteratedSuspension.base M Q.space Q.base)

end LinkHomology

end Canon

end
