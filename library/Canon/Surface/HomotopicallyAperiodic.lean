/-
Homotopically aperiodic homeomorphisms of punctured surfaces.
-/
import Canon.FundamentalGroup.FreeLoop
import Mathlib.Algebra.Group.Conj
import Mathlib.Topology.Homeomorph.Defs

/-!
# Homotopically aperiodic homeomorphisms

A homeomorphism `φ` of a punctured surface `S` acts on the conjugacy classes of the fundamental
group of `S`.  It is homotopically aperiodic, or homotopically pseudo-Anosov, when no power
`φⁿ`, `n > 0`, fixes the conjugacy class of an element which is neither trivial nor peripheral,
an element being peripheral when a closed curve in a punctured-disc neighbourhood of a puncture
represents it.

The punctured surface is taken as a bare topological space: neither the closed surface nor the
punctures are part of the data, and a punctured-disc neighbourhood of a puncture is a copy of the
closed unit disc without its centre which is closed in the space.

Thurston's hyperbolisation theorem characterises the homotopically aperiodic diffeomorphisms of a
punctured surface of finite type as those whose mapping torus carries a complete hyperbolic
metric.  That theorem is not proved in this library, and nothing here depends on it.

## Main definitions

* `Homeomorph.IsHomotopicallyAperiodic.IsPeripheral γ`: the element `γ` of `π₁(S, x)` is
  peripheral, in the sense used for homotopically aperiodic homeomorphisms.
* `Homeomorph.IsHomotopicallyAperiodic φ`: the homeomorphism `φ` is homotopically aperiodic.
-/

open Topology

namespace Homeomorph

variable {S : Type*} [TopologicalSpace S]

/-- An element `γ` of the fundamental group `π₁(S, x)` is *peripheral* if it is represented by a
closed curve lying in a punctured-disc neighbourhood of a puncture: there are a closed embedding
`f` into `S` of the closed unit disc of `ℂ` with its centre removed and a closed curve `c` in
the image of `f` such that `γ` represents the free loop `c`.

The trivial element is peripheral as soon as `S` has such a punctured disc, and no element is
peripheral when `S` is compact. -/
def IsHomotopicallyAperiodic.IsPeripheral {x : S} (γ : FundamentalGroup S x) : Prop :=
  ∃ f : ↥(Metric.closedBall (0 : ℂ) 1 \ {0}) → S, IsClosedEmbedding f ∧
    ∃ c : C(Circle, S), (∀ z, c z ∈ Set.range f) ∧ FundamentalGroup.RepresentsLoop γ c

/-- A homeomorphism `φ` of a space `S` is *homotopically aperiodic*, or *homotopically
pseudo-Anosov*, if for every integer `n > 0` and every element `γ` of a fundamental group
`π₁(S, x)` which is neither trivial nor peripheral, no conjugate of `γ` is equal to `φⁿ_*(γ)`.

Here `φⁿ_*(γ)` is the image of `γ` under the homomorphism `π₁(S, x) → π₁(S, φⁿ(x))` induced by
`φⁿ`, brought back to `π₁(S, x)` by the change of base point along a path `p` from `φⁿ(x)` to
`x`.  Another path changes it by a conjugation, so the condition is asked for every `p`; it says
that the closed curve `φⁿ ∘ c` is not freely homotopic to `c` when `c` represents `γ`.

See more: bonahon-liu-quantum-teichmuller-representations p.33
See more: bonahon-liu-quantum-teichmuller-representations p.33
Convention: stated for a homeomorphism of any space, at every base point; a punctured-disc neighbourhood of a puncture is the image of a closed embedding of the closed unit disc of `ℂ` without its centre; `φⁿ_*(γ)` is brought back to the base point along any path, which changes it by a conjugation. -/
def IsHomotopicallyAperiodic (φ : S ≃ₜ S) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (x : S) (γ : FundamentalGroup S x), γ ≠ 1 →
    ¬ IsHomotopicallyAperiodic.IsPeripheral γ → ∀ p : Path ((φ ^ n) x) x,
      ¬ IsConj γ (FundamentalGroup.fundamentalGroupMulEquivOfPath p
        (FundamentalGroup.map ((φ ^ n : S ≃ₜ S) : C(S, S)) x γ))

end Homeomorph
