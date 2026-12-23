import Canon.Published2.SurfaceGluing
import Canon.Skein.BoundaryTangle

/-!
# Lifts of a stated tangle to the pieces of a surface

Let a surface be glued from pieces along pairs of boundary edges. A tangle of the surface that
crosses the glued edges is cut into tangles of the pieces, its preimage. The new ends of these
tangles have no states yet. A choice of states that agree wherever two ends are glued to each other
makes the preimage a lift of the stated tangle. The splitting homomorphism of stated skein algebras
and the quantum trace are sums over the lifts.

## Main definitions

* `Published2.QuantumTrace.IsPreimage h T T₁`: the tangles `T₁ i` of the pieces are the preimage of
  `T`, where `h` is the gluing of the surface from the pieces.
* `Published2.QuantumTrace.lifts h T`: the lifts of the stated tangle `T`.
-/

namespace Published2.QuantumTrace

open Skein
open scoped Manifold ContDiff

universe u

variable {ι κ : Type*} {P : ι → Type u} [∀ i, TopologicalSpace (P i)]
  [∀ i, ChartedSpace (EuclideanHalfSpace 2) (P i)] [∀ i, IsManifold (𝓡∂ 2) ∞ (P i)]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {oP : ∀ i, Manifold.Orientation (𝓡∂ 2) (P i)} {o : Manifold.Orientation I S}
  {a b : κ → Set (Σ i, P i)} {pr : (Σ i, P i) → S} {L M : Type*}

/-- Let `pr` glue the surface `S` from the pieces `P i`. The tangles `T₁ i` of the pieces are the
**preimage** of the tangle `T` of `S`: a point of a thickened piece lies on a band of `T₁ i` exactly
when its image lies on a band of `T`.

See more: le-triangular p.13
Convention: there may be several pieces and several pairs of glued edges, where the source glues one pair of edges of one surface; the states of the tangles play no role. -/
def IsPreimage (_ : SurfaceGluing.IsGluing oP o a b pr) (T : StatedTangle I (I.boundary S) L)
    (T₁ : ∀ i, StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary (P i)) M) : Prop :=
  ∀ i, (T₁ i).1.1 = Prod.map (fun x => pr ⟨i, x⟩) id ⁻¹' T.1.1

/-- Let `pr` glue the surface `S` from the pieces `P i`. The **lifts** of a stated tangle `T` of `S`
are the families of stated tangles `T₁ i` of the pieces that are the preimage of `T` and whose
states are compatible with those of `T` and with each other. That is, an end over the boundary of
`S` keeps its state, and two ends that are glued to each other have the same state.

See more: le-triangular p.13
See more: costantino-le-stated-skein p.17
See more: bonahon-wong-quantum-traces p.13
Convention: there may be several pieces and several pairs of glued edges; the states may be taken from any set `L`, not only the two signs; `T` may be any tangle, not only one that is vertically transverse to the glued edges, and has no lifts if its preimage is no family of tangles. -/
def lifts (h : SurfaceGluing.IsGluing oP o a b pr) (T : StatedTangle I (I.boundary S) L) :
    Set (∀ i, StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary (P i)) L) :=
  {T₁ | IsPreimage h T T₁ ∧
    (∀ i l, ∀ p : P i × ℝ, pr ⟨i, p.1⟩ ∈ I.boundary S →
      (p ∈ (T₁ i).1.2 l ↔ (pr ⟨i, p.1⟩, p.2) ∈ T.1.2 l)) ∧
    ∀ i k l, ∀ (p : P i × ℝ) (q : P k × ℝ), pr ⟨i, p.1⟩ = pr ⟨k, q.1⟩ → p.2 = q.2 →
      (p ∈ (T₁ i).1.2 l ↔ q ∈ (T₁ k).1.2 l)}

end Published2.QuantumTrace
