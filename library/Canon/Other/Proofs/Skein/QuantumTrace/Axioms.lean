import Canon.Other.Proofs.Skein.ChekhovFock.Algebra
import Canon.Other.Proofs.Skein.QuantumTrace.GluingEmbedding
import Canon.Other.Proofs.Skein.QuantumTrace.StateSum

/-!
# The properties that characterise the quantum trace

The state sum property under gluing along one pair of edges, and the values on single arcs in an
ideal triangle.
-/

noncomputable section

open scoped TensorProduct

namespace Canon

open Skein BasedQuantumTorus

variable {S : MarkedSurface}

/-- The tangle has no loop and one arc, whose projection to the surface is injective and whose
framing points vertically upwards everywhere: it projects to a single embedded arc.


-/
def Skein.Tangle.IsVerticalArc (α : Tangle S.punctured) : Prop :=
  α.numLoops = 0 ∧ α.numArcs = 1 ∧
    ∀ i, Set.InjOn (fun t => (α.arc i t).proj.1) (Set.Icc 0 1) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ c > (0 : ℝ), (α.arc i t).vector = (0, c)

/-- The end `p` of the tangle lies over the edge `i` of the triangulation. -/
def IdealTriangulation.EndOnEdge (T : IdealTriangulation S) (α : Tangle S.punctured) (p : α.End)
    (i : Fin T.numEdges) : Prop :=
  ((α.endPoint p).proj.1 : S.carrier) ∈ (T.edge i).inner

variable (ω : ℂˣ)

/-- An assignment of an element of the Chekhov–Fock algebra of the triangulation to every stated
tangle, for every connected surface with an ideal triangulation. -/
abbrev TraceAssignment : Type 1 :=
  ∀ (S : MarkedSurface) (T : IdealTriangulation S), ConnectedSpace S.carrier →
    StatedTangle S.punctured → T.gluing.ChekhovFockAlgebra ω

/-- The State Sum Property of Bonahon and Wong for an assignment `τ`. When a triangulated surface
`S` is obtained by gluing two boundary edges, either of one triangulated connected surface or of
two, and the stated tangle `α` is glued from the tangles `β k`, then the image of `τ α` under the
gluing embedding is the sum over compatible states of the values, respectively the tensor
products of the values, on the stated pieces.

-/
def HasStateSumProperty (τ : TraceAssignment ω) : Prop :=
  ∀ (S : MarkedSurface) (T : IdealTriangulation S) (hS : ConnectedSpace S.carrier)
    (G : SurfaceGluing S) (hG : ∀ k, ConnectedSpace (G.piece k).carrier)
    (Tp : ∀ k, IdealTriangulation (G.piece k)) (π : ∀ k, Fin (Tp k).numEdges → Fin T.numEdges)
    (α : StatedTangle S.punctured) (β : ∀ k, Tangle (G.piece k).punctured),
    G.numCuts = 1 → G.IsCompatible T Tp π → G.IsPreimage α.toTangle β →
    (∀ k₁, (∀ k, k = k₁) →
      gluingMap ω T.gluing.skewAdjacency ω (Tp k₁).gluing.skewAdjacency (π k₁) (τ S T hS α) =
        ∑ s ∈ G.compatibleStates α β, τ _ (Tp k₁) (hG k₁) ⟨β k₁, s k₁⟩) ∧
    ∀ k₁ k₂, k₁ ≠ k₂ → (∀ k, k = k₁ ∨ k = k₂) →
      gluingMapTensor ω T.gluing.skewAdjacency ω (Tp k₁).gluing.skewAdjacency ω
          (Tp k₂).gluing.skewAdjacency (π k₁) (π k₂) (τ S T hS α) =
        ∑ s ∈ G.compatibleStates α β,
          τ _ (Tp k₁) (hG k₁) ⟨β k₁, s k₁⟩ ⊗ₜ[ℂ] τ _ (Tp k₂) (hG k₂) ⟨β k₂, s k₂⟩

/-- The values of an assignment `f` to stated tangles on the corner arcs of an ideal triangle:
on a vertically framed embedded arc whose end `p` is on the side after that of its end `q` in the
boundary orientation, the value is `0` for the signs `(-, +)` of `(p, q)` and otherwise the Weyl
ordered monomial with the signs as exponents. These are the values that define the trace of the
triangle on its stated skein algebra.


-/
def IdealTriangulation.HasCornerValues {R : Type*} [CommRing R] (T : IdealTriangulation S)
    (ω : Rˣ) (f : StatedTangle S.punctured → T.gluing.ChekhovFockAlgebra ω) : Prop :=
  ∀ (α : StatedTangle S.punctured) (p q : α.End), α.IsVerticalArc → p ≠ q →
    ∀ t n, T.EndOnEdge α.toTangle p (T.gluing.side t (n + 1)) →
      T.EndOnEdge α.toTangle q (T.gluing.side t n) →
        f α = if α.state p = -1 ∧ α.state q = 1 then 0
          else monomial ω T.gluing.skewAdjacency
            (Pi.single (T.gluing.side t (n + 1)) (α.state p : ℤ) +
              Pi.single (T.gluing.side t n) (α.state q : ℤ))

/-- The values of Bonahon and Wong on a vertically framed embedded arc in an ideal triangle with
its triangulation, for an assignment `f` to stated tangles. (a) At a corner, the values of
`IdealTriangulation.HasCornerValues`. (b) If `p` is above `q` on one side and before it in the
boundary orientation, the values for `(+, +)` and `(-, -)` are `0`, for `(+, -)` it is `-ω⁻⁵` and
for `(-, +)` it is `ω⁻¹`.


-/
def IdealTriangulation.HasTriangleValues {R : Type*} [CommRing R] (T : IdealTriangulation S)
    (ω : Rˣ) (f : StatedTangle S.punctured → T.gluing.ChekhovFockAlgebra ω) : Prop :=
  T.HasCornerValues ω f ∧
    ∀ (α : StatedTangle S.punctured) (p q : α.End), α.IsVerticalArc → p ≠ q →
      ∀ i, T.EndOnEdge α.toTangle p i → T.EndOnEdge α.toTangle q i →
        (α.endPoint q).height < (α.endPoint p).height →
        MarkedSurface.BoundaryPrecedes ((α.endPoint p).proj.1 : S.carrier)
          ((α.endPoint q).proj.1 : S.carrier) →
          f α = if α.state p = α.state q then 0
            else if α.state p = 1 then (-((ω ^ (-5 : ℤ) : Rˣ) : R)) • 1
            else ((ω⁻¹ : Rˣ) : R) • 1

/-- The Elementary Cases of Bonahon and Wong for an assignment `τ`: on every ideal triangle it
takes the values of `IdealTriangulation.HasTriangleValues`.

-/
def HasElementaryValues (τ : TraceAssignment ω) : Prop :=
  ∀ (S : MarkedSurface) (T : IdealTriangulation S) (hS : ConnectedSpace S.carrier),
    S.IsIdealTriangle → T.HasTriangleValues ω (τ S T hS)

end Canon
