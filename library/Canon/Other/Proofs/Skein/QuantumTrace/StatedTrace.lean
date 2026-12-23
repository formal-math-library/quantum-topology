import Canon.Other.Proofs.Skein.QuantumTrace.Axioms
import Canon.Other.Proofs.Skein.Stated.Algebra
import Mathlib.RingTheory.PiTensorProduct

/-!
# The quantum trace on stated skein algebras

The trace of a triangulated surface is the map through which the decomposition into triangles,
followed by the traces of the triangles, factors.
-/

noncomputable section

open scoped Manifold TensorProduct

namespace Canon.IdealTriangulation

open Skein BasedQuantumTorus MulOpposite

variable {S : MarkedSurface} {R : Type*} [CommRing R]

/-- `T.IsQuantumTrace ω f`: the algebra homomorphism `f` from the stated skein algebra at
`A^(1/2) = ω⁻¹` is the quantum trace of the triangulation `T`. There are a cutting of the surface
into ideal triangles, triangulations of these assembling to `T`, and algebra homomorphisms of
their stated skein algebras with the values on corner arcs that define the trace of a triangle,
such that for every stated tangle cut into tangles in the triangles, `f` of its class, read in the
tensor product of the triangles, is the sum over compatible states of the tensor products of their
values on the stated tangles so obtained.


-/
def IsQuantumTrace (T : IdealTriangulation S) (ω : Rˣ)
    (f : StatedSkeinAlgebra S.puncturedOrientation ω⁻¹ →ₐ[R]
      (T.gluing.balancedAlgebra ω)ᵐᵒᵖ) : Prop :=
  ∃ (G : SurfaceGluing S) (Tp : ∀ k, IdealTriangulation (G.piece k))
    (π : ∀ k, Fin (Tp k).numEdges → Fin T.numEdges)
    (g : ∀ k, StatedSkeinAlgebra (G.piece k).puncturedOrientation ω⁻¹ →ₐ[R]
      ((Tp k).gluing.ChekhovFockAlgebra ω)ᵐᵒᵖ),
    (∀ k, (G.piece k).IsIdealTriangle) ∧ G.IsCompatible T Tp π ∧
    (∀ k, (Tp k).HasCornerValues ω fun α =>
      unop (g k (StatedSkeinAlgebra.mk (G.piece k).puncturedOrientation ω⁻¹ α))) ∧
    ∀ (α : StatedTangle S.punctured) (β : ∀ k, Tangle (G.piece k).punctured),
      G.IsPreimage α.toTangle β →
        gluingMapPi ω T.gluing.skewAdjacency ω (fun k => (Tp k).gluing.skewAdjacency) π
            (unop (f (StatedSkeinAlgebra.mk S.puncturedOrientation ω⁻¹ α)) :
              T.gluing.balancedAlgebra ω) =
          ∑ s ∈ G.compatibleStates α β, PiTensorProduct.tprod R fun k =>
            unop (g k (StatedSkeinAlgebra.mk (G.piece k).puncturedOrientation ω⁻¹ ⟨β k, s k⟩))

end Canon.IdealTriangulation
