import Canon.Other.Proofs.Lemmas.Skein.Stated.ClassSum
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Assembly

/-!
# The quantum trace from the state sums of classes

The sum over compatible states of the tensor products of the classes of the pieces is the state
sum of every family of traces on the pieces: apply the traces to it. So an invariant made of these
sums that satisfies the relations gives a quantum trace.
-/

noncomputable section

open scoped Manifold TensorProduct

namespace Canon.QuantumTrace

open Skein BasedQuantumTorus MulOpposite

variable {S : MarkedSurface} {R : Type*} [CommRing R] {G : SurfaceGluing S}
  {ω : Rˣ} {Tp : ∀ k, IdealTriangulation (G.piece k)}
  (g : ∀ k, StatedSkeinAlgebra (G.piece k).puncturedOrientation ω⁻¹ →ₐ[R]
    ((Tp k).gluing.ChekhovFockAlgebra ω)ᵐᵒᵖ)

/-- The traces of the pieces on a tensor product of classes. -/
def piecesMap : (⨂[R] k, StatedSkeinAlgebra (G.piece k).puncturedOrientation ω⁻¹) →ₗ[R]
    ⨂[R] k, (Tp k).gluing.ChekhovFockAlgebra ω :=
  PiTensorProduct.map fun k => (MulOpposite.opLinearEquiv R).symm.toLinearMap ∘ₗ (g k).toLinearMap

/-- On a tensor product of classes the traces act factor by factor. -/
lemma piecesMap_tprod (x : ∀ k, StatedSkeinAlgebra (G.piece k).puncturedOrientation ω⁻¹) :
    piecesMap g (PiTensorProduct.tprod R x) = PiTensorProduct.tprod R fun k => unop (g k (x k)) :=
  PiTensorProduct.map_tprod _ x

/-- The traces reverse products. -/
lemma piecesMap_mul
    (x y : ⨂[R] k, StatedSkeinAlgebra (G.piece k).puncturedOrientation ω⁻¹) :
    piecesMap g (x * y) = piecesMap g y * piecesMap g x := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r a =>
    induction y using PiTensorProduct.induction_on with
    | smul_tprod s b =>
      rw [PiTensorProduct.smul_tprod_mul_smul_tprod]
      simp only [map_smul, piecesMap_tprod]
      rw [PiTensorProduct.smul_tprod_mul_smul_tprod, mul_comm r s]
      exact congrArg _ (congrArg _ (funext fun k => by simp [map_mul]))
    | add a b ha hb => simp only [mul_add, map_add, ha, hb, add_mul]
  | add a b ha hb => simp only [add_mul, map_add, ha, hb, mul_add]

/-- The traces send one to one. -/
lemma piecesMap_one : piecesMap g 1 = 1 := by
  rw [PiTensorProduct.one_def, piecesMap_tprod, PiTensorProduct.one_def]
  exact congrArg _ (funext fun k => by simp)

/-- The state sum of the traces is their value on the state sum of classes. -/
lemma traceSum_eq (α : StatedTangle S.punctured) (β : ∀ k, Tangle (G.piece k).punctured) :
    traceSum g α β = piecesMap g (G.classSum ω⁻¹ α β) := by
  simp only [traceSum, SurfaceGluing.classSum, SurfaceGluing.stateValue, map_sum, piecesMap_tprod]
  rfl

end Canon.QuantumTrace

end
