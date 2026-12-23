/-
The framed link of a bottom tangle with zero linking matrix and of signs.
-/
import Canon.Diagram.BottomClosure
import Canon.Diagram.BottomTangleLinkingMatrix

/-!
# The framed link `L(T; ε₁, …, εₙ)`

Let `T` be a bottom tangle with `n` components whose linking matrix is zero, and let `ε₁, …, εₙ`
be signs.  The framed link `L(T; ε₁, …, εₙ)` is the closure of `T` with the framing `εᵢ` on the
`i`-th component in place of its own, which is `0`.  It is an algebraically split link with
framings `±1`, so that surgery along it turns the 3-sphere into an integral homology sphere.

## Main definitions

* `Published3.IsSignFramedClosure w ε K`: the framed link `K` in the 3-sphere is
  `L(T; ε₁, …, εₙ)` for the bottom tangle `T` drawn by the sliced word `w`.
-/

open scoped Manifold ContDiff

namespace Published3

/-- The framed link `K` in the 3-sphere, with `n` numbered and directed components, is the link
**`L(T; ε₁, …, εₙ)`** of the bottom tangle `T` drawn by the sliced word `w` and of the signs
`ε₁, …, εₙ`: the tangle `T` has `n` components and its linking matrix is zero, the underlying link
of `K` is the closure of `T`, and the `i`-th component of `K` has the framing `εᵢ`, whereas the
closure of `T`, framed as `T` is, has the framing `0` there.

See more: habiro-le-unified-simple-lie p.24
Convention: a framed link up to isotopy is given by its representatives, so this is a relation: every framed link isotopic to one that satisfies it, component by component, does too; the tangle is given by a sliced drawing with its blackboard framing, and framings are integers, the self-linking numbers. -/
def IsSignFramedClosure (w : List (List Diagram.Elementary)) {n : ℕ} (ε : Fin n → ℤˣ)
    (K : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) : Prop :=
  Diagram.Sliced.bottomTangleLinkingMatrix w n = 0 ∧
    ∃ L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n,
      Diagram.Sliced.IsClosureLink w n L ∧ K = ⟨L.toLink, fun i => (ε i : ℤ)⟩

end Published3
