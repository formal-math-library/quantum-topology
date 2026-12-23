import Canon.WFoam.ArrowAlgebra
import Canon.KashiwaraVergne.TanExp
import Canon.KashiwaraVergne.Tder
import Canon.RingTheory.GradedCompletionExp
import Mathlib.Data.Fin.VecNotation

/-!
# The tangential automorphism attached to a vertex value

Bar-Natan and Dancso, *Finite type invariants of w-knotted objects II*, Section 4.5, pass
from a homomorphic expansion of w-tangled foams to a solution of the Kashiwara–Vergne
equations: the value `V` of the expansion on the vertex is written as `V = e^b e^{uD}`, with
wheels `b` below the trees of a tangential derivation `D`, and the solution is the element
`F = e^{D^{21}}` of `TAut_2`.

## Main definitions

* `WFoamB.IsVertexTangentialAut V L`: `F = e^L` is the tangential automorphism `e^{D^{21}}`
  attached to an element `V = e^b e^{uD}` of the completed algebra of arrow diagrams on two
  strands.

`VertexAut/Sanity.lean` computes the automorphism of the exponential of one arrow and reads
the term of degree two of `F` off the term of degree one of `V`.
-/

namespace WFoamB

variable {K : Type*} [Field K] [CharZero K]

/-- `F = e^L` is the **tangential automorphism attached to the vertex value `V`**: the
element `V` of the completed algebra `𝒜ˢʷ(↑₂)` of arrow diagrams on two strands has the form
`V = e^b e^{uD}`, and `F = e^{D^{21}}` in `TAut_2 = exp (tder_2)`. Here `b` is a combination
of cyclic words in `x₁, x₂`, read as its sum of wheels, `D` is a tangential derivation in
`tder_2`, and `u` sets the head of each tree of `D` above its tails; the wheels lie below the
trees. The derivation `D^{21}` is `D` with the indices of its two strands exchanged: for `D`
with the tuple `(a₁(x₁, x₂), a₂(x₁, x₂))` it has the tuple `(a₂(x₂, x₁), a₁(x₂, x₁))`. The
exponential of a tangential derivation `E` is the automorphism `f ↦ ∑ k, E^k f / k!`. This is
a relation between `V` and `L`: it holds when some pair `b`, `D` of this kind exists, and it
does not use that `V` determines `D`.

See more: standard textbooks
See more: bar-natan-dancso-w-knotted-ii p.44
See more: bar-natan-dancso-w-knotted-ii p.45
Convention: V is any element of the completed algebra of arrow diagrams on two strands, in the source the value of a homomorphic expansion on the vertex; the element F of TAut_2 is given by the tangential derivation L with F = exp L; K is a field of characteristic zero; strands 1, 2 are the indices 0, 1; in a product the left factor lies below, so the wheels of b lie below the trees of D. -/
def IsVertexTangentialAut (V : GradedCompletion (ArrowAlgebra.degreePart K 2))
    (L : KV.tder K 2) : Prop :=
  ∃ (b : KV.tr K (Fin 2)) (D : KV.tder K 2),
    V = GradedCompletion.exp (ArrowAlgebra.wheelSum (Submodule.Quotient.mk b)) *
      GradedCompletion.exp (ArrowAlgebra.upper D 0) ∧
    KV.tanExp (L : Fin 2 → KV.Ass K (Fin 2)) =
      KV.tanExp (KV.ins ![some 1, some 0] (D : Fin 2 → KV.Ass K (Fin 2)))

end WFoamB
