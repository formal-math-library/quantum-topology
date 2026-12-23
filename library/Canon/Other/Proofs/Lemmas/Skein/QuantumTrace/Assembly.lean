import Canon.Other.Proofs.Lemmas.Skein.BasedQuantumTorus.GluingPi
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.StateValue
import Canon.Other.Proofs.Lemmas.Skein.StateSumEmpty
import Canon.Other.Proofs.Lemmas.Skein.Stated.Lift
import Canon.Other.Proofs.Skein.QuantumTrace.StatedTrace

/-!
# The quantum trace from invariant state sums

If the state sum of the triangle traces does not change under isotopy and every tangle is isotopic
to one with inverse images, it is an invariant of all stated tangles, multiplicative for stacking.
When this invariant also satisfies the relations and takes values in the image of the balanced
algebra, it is a quantum trace.
-/

noncomputable section

open scoped Manifold TensorProduct

namespace Canon.QuantumTrace

open Skein BasedQuantumTorus MulOpposite

variable {S : MarkedSurface} {R : Type*} [CommRing R] {ω : Rˣ} {G : SurfaceGluing S}
  {Tp : ∀ k, IdealTriangulation (G.piece k)}
  (g : ∀ k, StatedSkeinAlgebra (G.piece k).puncturedOrientation ω⁻¹ →ₐ[R]
    ((Tp k).gluing.ChekhovFockAlgebra ω)ᵐᵒᵖ)

/-- The values of the triangle traces on stated tangles. -/
def pieceValue (k : Fin G.numPieces) (a : StatedTangle (G.piece k).punctured) :
    (Tp k).gluing.ChekhovFockAlgebra ω :=
  unop (g k (StatedSkeinAlgebra.mk (G.piece k).puncturedOrientation ω⁻¹ a))

/-- The values on isotopic tangles are equal. -/
lemma pieceValue_eq_of_isIsotopic (k : Fin G.numPieces) (a b : StatedTangle (G.piece k).punctured)
    (h : a.IsIsotopic b) : pieceValue g k a = pieceValue g k b := by
  have e : TangleClass.mk a = TangleClass.mk b := Quotient.sound h
  simp only [pieceValue, StatedSkeinAlgebra.mk, freeClass, e]

/-- The state sum of the triangle traces. -/
def traceSum (α : StatedTangle S.punctured) (β : ∀ k, Tangle (G.piece k).punctured) :
    ⨂[R] k, (Tp k).gluing.ChekhovFockAlgebra ω :=
  G.stateValue R (pieceValue g) α β

end Canon.QuantumTrace

end
