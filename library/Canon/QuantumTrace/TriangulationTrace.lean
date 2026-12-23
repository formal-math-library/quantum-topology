/-
The quantum trace of a triangulated surface as a homomorphism of its stated skein algebra.
-/
import Canon.QuantumTrace.ReducedTrace

/-!
# The quantum trace of a triangulated surface

Let `(S, lam)` be an oriented surface with an ideal triangulation.  Cutting `S` along the edges
of `lam` gives two embeddings into tensor products over the faces: the triangular decomposition
of the stated skein algebra of `S`, with values in the tensor power of the stated skein algebra
of the triangle, and the embedding of the balanced Chekhov–Fock algebra of `lam` in the tensor
power of that of the triangle.  The quantum trace of `(S, lam)` is the homomorphism of algebras
from the stated skein algebra of `S` to the balanced Chekhov–Fock algebra of `lam` which these
two embeddings carry to the tensor power of the quantum trace of the triangle.

## Main definitions

* `Skein.IsTriangulationQuantumTrace w o' lam τ Tr`: the homomorphism `Tr` from the stated skein
  algebra of `S` is the quantum trace of the triangulated surface `(S, lam)`.
-/

open scoped Manifold ContDiff TensorProduct
open MulOpposite

universe u v t

namespace Skein

/-- The homomorphism of algebras `Tr`, from the stated skein algebra of the oriented surface `S`
at `A^(1/2) = w⁻¹` to the opposite of the balanced Chekhov–Fock algebra at `w` of the ideal
triangulation `lam` of `S`, is the *quantum trace* of the triangulated surface `(S, lam)`, the
faces of `lam` being read on the ideal triangle `(D, τ)`.

That is, there are

* a homomorphism `θ` from the stated skein algebra of `S` to the tensor product, over the faces
  of `lam`, of the stated skein algebra of the triangle, which is the triangular decomposition
  for `lam` (`Skein.IsTriangularDecomposition`), and
* a homomorphism `trT` from the stated skein algebra of the triangle to the opposite of its
  balanced Chekhov–Fock algebra, which is the quantum trace of the triangle: read on the opposite
  of the stated skein algebra, it is the quantum trace `Skein.IsStatedQuantumTrace` of the
  triangle with its one face,

such that the square of the four maps commutes: for every `x`, the embedding
`[Z ^ k] ↦ ⊗_f [Z ^ (k on f)]` of the balanced Chekhov–Fock algebra of `lam` in the tensor
power of that of the triangle sends `Tr x` to the image of `θ x` under the tensor power of
`trT`.

See more: korinman-stated-skein-survey p.20
Convention: the target is the opposite of the balanced Chekhov–Fock algebra of Bonahon and Wong, in which the generators of two sides of a face that follow each other counterclockwise commute up to w²; the surface is any smooth oriented surface with an ideal triangulation, and existence of `θ` and `trT` is part of the condition. -/
def IsTriangulationQuantumTrace {R : Type*} [CommRing R] (w : Rˣ) {S D : Type u}
    [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D]
    {o : Manifold.Orientation (𝓡∂ 2) S} (o' : Manifold.Orientation (𝓡∂ 2) D)
    {F : Type v} {E : Type t} [Fintype F] (lam : Surface.IdealTriangulation S F E)
    (τ : Surface.IdealTriangulation D Unit (Fin 3))
    (Tr : StatedSkein o R w⁻¹ →ₐ[R] (↥(ChekhovFock.balanced w lam.side))ᵐᵒᵖ) : Prop :=
  ∃ (θ : StatedSkein o R w⁻¹ →ₐ[R] ⨂[R] _ : F, StatedSkein o' R w⁻¹)
    (trT : StatedSkein o' R w⁻¹ →ₐ[R] (↥(ChekhovFock.balanced w τ.side))ᵐᵒᵖ),
    IsTriangularDecomposition lam τ θ ∧
    IsStatedQuantumTrace w o' τ τ (AlgHom.opComm trT) ∧
    ∀ x : StatedSkein o R w⁻¹, IsStatedQuantumTrace.faceHom w lam τ (Tr x).unop =
      PiTensorProduct.map (fun _ => (opLinearEquiv R).symm.toLinearMap ∘ₗ trT.toLinearMap) (θ x)

end Skein
