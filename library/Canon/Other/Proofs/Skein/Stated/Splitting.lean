import Canon.Other.Proofs.Skein.QuantumTrace.StateSum
import Canon.Other.Proofs.Skein.Stated.Algebra
import Mathlib.RingTheory.PiTensorProduct

/-!
# Splitting homomorphisms of stated skein algebras

Cutting a surface along ideal arcs induces an algebra homomorphism of stated skein algebras, which
sends a tangle meeting the cut well to the sum of its stated lifts. Cuts into triangles give the
triangular decomposition.
-/

noncomputable section

open scoped Manifold TensorProduct

namespace Canon.SurfaceGluing

open Skein

variable {S : MarkedSurface} {R : Type*} [CommRing R]

/-- A splitting homomorphism of the gluing `G`, whose only piece `G.piece k` is the cut surface:
an algebra homomorphism that sends the class of a stated tangle `α` with inverse image `β` in the
cut surface to the sum of the classes of its lifts: `β` with the states compatible with `α`.


-/
def IsSplittingHom (G : SurfaceGluing S) (k : Fin G.numPieces) (u : Rˣ)
    (θ : StatedSkeinAlgebra S.puncturedOrientation u →ₐ[R]
      StatedSkeinAlgebra (G.piece k).puncturedOrientation u) : Prop :=
  (∀ j, j = k) ∧
    ∀ (α : StatedTangle S.punctured) (β : ∀ j, Tangle (G.piece j).punctured),
      G.IsPreimage α.toTangle β →
        θ (StatedSkeinAlgebra.mk S.puncturedOrientation u α) =
          ∑ s ∈ G.compatibleStates α β,
            StatedSkeinAlgebra.mk (G.piece k).puncturedOrientation u ⟨β k, s k⟩

/-- A triangular decomposition map of the gluing `G`, whose pieces are ideal triangles: an algebra
homomorphism to the tensor product of the stated skein algebras of the triangles that sends the
class of a stated tangle with inverse images `β` in the triangles to the sum over compatible
states of the tensor products of the classes of the so stated `β`, its lifts.


-/
def IsTriangularDecomposition (G : SurfaceGluing S) (u : Rˣ)
    (ρ : StatedSkeinAlgebra S.puncturedOrientation u →ₐ[R]
      ⨂[R] k, StatedSkeinAlgebra (G.piece k).puncturedOrientation u) : Prop :=
  (∀ k, (G.piece k).IsIdealTriangle) ∧
    ∀ (α : StatedTangle S.punctured) (β : ∀ k, Tangle (G.piece k).punctured),
      G.IsPreimage α.toTangle β →
        ρ (StatedSkeinAlgebra.mk S.puncturedOrientation u α) =
          ∑ s ∈ G.compatibleStates α β, PiTensorProduct.tprod R fun k =>
            StatedSkeinAlgebra.mk (G.piece k).puncturedOrientation u ⟨β k, s k⟩

/-- The square of gluings in diagram (26): `G₁` and `G₂` cut the surface along one arc each, the two
arcs not meeting, `H₁` and `H₂` cut the results along what lies over the other arc, each cut surface
is one piece, and the surfaces so reached are the same one with the same projection to the first
surface. Read from the cut surface these glue two pairs of boundary edges, in either order.


-/
def AreSuccessiveCuts (G₁ G₂ : SurfaceGluing S) {k₁ : Fin G₁.numPieces} {k₂ : Fin G₂.numPieces}
    (H₁ : SurfaceGluing (G₁.piece k₁)) (H₂ : SurfaceGluing (G₂.piece k₂))
    (l₁ : Fin H₁.numPieces) (l₂ : Fin H₂.numPieces) : Prop :=
  G₁.numCuts = 1 ∧ G₂.numCuts = 1 ∧ H₁.numCuts = 1 ∧ H₂.numCuts = 1 ∧
    (∀ j, j = k₁) ∧ (∀ j, j = k₂) ∧ (∀ j, j = l₁) ∧ (∀ j, j = l₂) ∧
    (∀ c₁ c₂, Disjoint (G₁.cutArc c₁).inner (G₂.cutArc c₂).inner) ∧
    (∀ d c₂, G₁.projImage k₁ (H₁.cutArc d).inner = (G₂.cutArc c₂).inner) ∧
    (∀ d c₁, G₂.projImage k₂ (H₂.cutArc d).inner = (G₁.cutArc c₁).inner) ∧
    H₁.piece l₁ = H₂.piece l₂ ∧
    ∀ x y, HEq x y → G₁.proj k₁ (H₁.proj l₁ x) = G₂.proj k₂ (H₂.proj l₂ y)

end Canon.SurfaceGluing
