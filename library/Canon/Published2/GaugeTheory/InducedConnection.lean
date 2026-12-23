/-
The connection induced by a homomorphism of structure groups.
-/
import Canon.Gauge.Connection

/-!
# Induced connections

A homomorphism `h : G → G'` of Lie groups turns a principal `G`-bundle with a connection into a
principal `G'`-bundle with a connection.  For the trivial bundle over a manifold `M` and groups of
matrices, a connection is a one-form on `M` with values in the Lie algebra of the group, and the
form of the new connection is the old one composed with the differential of `h`.

## Main definitions

* `Published2.GaugeTheory.IsInducedConnection h A A'`: the connection `A'` is induced by the
  connection `A` and the homomorphism `h`.
-/

open Gauge
open scoped Manifold ContDiff

namespace Published2.GaugeTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {𝔹 : Type*} [NormedRing 𝔹] [NormedAlgebra ℝ 𝔹]
  {G : Submonoid 𝔸} {G' : Submonoid 𝔹}

/-- The connection `A'` on the trivial `G'`-bundle over `M` is **induced** by the connection `A` on
the trivial `G`-bundle and the homomorphism `h` of structure groups: at each tangent vector the form
`A'` is the value of `A` mapped by the differential of `h`.  This differential sends an element `X`
of the Lie algebra of `G` to the `X'` such that `h (exp (t X)) = exp (t X')` for all real `t`.

Original citation: Kobayashi, Nomizu, Foundations of Differential Geometry I.
See more: Freed, Differential geometry (lecture notes), (13.43) and Lecture 27
See more: freed-classical-chern-simons p.9
Convention: on the trivial bundle of a group of matrices, where a connection is given by its form on the base; `h` may be any homomorphism, as in the first source; the second takes an inclusion. -/
def IsInducedConnection (h : G →* G') (A : Connection I M G) (A' : Connection I M G') : Prop :=
  ∀ (x : M) (v : Fin 1 → TangentSpace I x) (t : ℝ),
    (h ⟨NormedSpace.exp (t • A x v), A.mem_lieAlgebra' x v t⟩ : 𝔹) = NormedSpace.exp (t • A' x v)

end Published2.GaugeTheory
