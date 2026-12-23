/-
Systems of meridian discs of a handlebody.
-/
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Systems of meridian discs

A handlebody can be cut along disjoint discs, whose boundaries are curves on its boundary surface,
into balls.  The curves of one colour of a Heegaard diagram bound such discs in one of the two
handlebodies of the Heegaard splitting.

## Main definitions

* `Published3.HeegaardDiagram.BoundMeridianDiscs H S c`: the curves `c i` on the boundary surface
  `S` of the handlebody `H` bound a system of meridian discs.
-/

open Set Metric Topology

namespace Published3.HeegaardDiagram

/-- The curves `c i` *bound a system of meridian discs* of the handlebody `H` with the boundary
surface `S`: there are disjoint discs in `H`, properly embedded with the curves as their boundaries,
which cut `H` into closed balls.

The discs are thickened to disjoint copies of `D² × [-1, 1]`, which meet `S` in `∂D² × [-1, 1]`.
The disc of index `i` is the middle level of its copy.  To cut `H` along the discs means to take the
open thickenings `D² × (-1, 1)` away; each component of the rest is a closed ball.

See more: standard textbooks
Convention: handlebody and surface are subsets of any space, and that `S` bounds `H` is not part of the condition; any number of balls is allowed, one for a minimal system. -/
def BoundMeridianDiscs {M : Type*} [TopologicalSpace M] (H S : Set M) {n : ℕ} (c : Fin n → Set M) :
    Prop :=
  ∃ F : Fin n × closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1 → H, IsEmbedding F ∧
    (∀ p, (F p : M) ∈ S ↔ ‖(p.2.1 : ℂ)‖ = 1) ∧
    (∀ i, c i = (fun p => (F p : M)) '' {p | p.1 = i ∧ ‖(p.2.1 : ℂ)‖ = 1 ∧ (p.2.2 : ℝ) = 0}) ∧
    ∀ x : ↥(F '' {p | |(p.2.2 : ℝ)| < 1})ᶜ,
      Nonempty (connectedComponent x ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)

end Published3.HeegaardDiagram
