/-
The quantum trace of a triangulated surface on its stated skein algebra.
-/
import Canon.QuantumTrace.Trace
import Canon.Skein.Splitting
import Canon.Skein.StatedAlgebra
import Canon.Surface.IdealTriangulation.Smooth
import Canon.Lemmas.QuantumTrace.FaceTensor
import Canon.Lemmas.QuantumTrace.TorusMap
import Canon.Lemmas.Skein.TriangleCut

/-!
# The quantum trace on the stated skein algebra

For a surface with an ideal triangulation, the quantum trace is a homomorphism from the stated
skein algebra to the balanced Chekhov–Fock algebra of the triangulation.  With the triangular
decomposition of Lê it has a short description.  Cutting the surface into the faces of the
triangulation embeds the stated skein algebra in the tensor product of the stated skein algebras
of the faces, and the balanced Chekhov–Fock algebra in the tensor product of the balanced
Chekhov–Fock algebras of the faces.  The quantum trace of a triangle is given by its values on
the arcs that turn around the corners, and the quantum trace of the surface is the homomorphism
that the two embeddings carry to the tensor product of the quantum traces of the faces.

## Main definitions

* `Skein.IsStatedQuantumTrace.faceWeight lam τ f`: the balanced weight on the three edges of the
  triangle that a balanced weight on the edges of `lam` gives on the three sides of the face `f`.
* `Skein.IsStatedQuantumTrace.faceHom w lam τ`: the homomorphism from the balanced Chekhov–Fock
  algebra of `lam` to the tensor product, over the faces, of the balanced Chekhov–Fock algebra of
  the triangle.
* `Skein.IsStatedQuantumTrace.TriangleValues w τ t`: the function `t` on the stated tangles of
  the triangle takes the values of the quantum trace of the triangle on the corner arcs.
* `Skein.IsStatedQuantumTrace w o' lam τ TrS`: the homomorphism `TrS` from the stated skein
  algebra of the triangulated surface `(S, lam)` to the balanced Chekhov–Fock algebra of `lam`
  is the quantum trace.
-/

open scoped Manifold ContDiff TensorProduct
open MulOpposite

universe u v t

namespace Skein

namespace IsStatedQuantumTrace

/-- The weight that a balanced weight `k` on the edges of the ideal triangulation `lam` gives on
the face `f`, read on the triangle `τ`, which has one face and three edges: the balanced weight
on the three edges of `τ` whose value at the edge of the side `i` of the triangle is the value
of `k` at the edge of `lam` on which the side `i` of the face `f` lies.  It is additive in
`k`. -/
noncomputable def faceWeight {S D : Type*} [TopologicalSpace S] [TopologicalSpace D] {F E : Type*}
    (lam : Surface.IdealTriangulation S F E) (τ : Surface.IdealTriangulation D Unit (Fin 3))
    (f : F) : Surface.balancedExponents lam.side →+ Surface.balancedExponents τ.side where
  toFun k := ⟨fun e => (k : E → ℤ) (lam.side f (Function.invFun (τ.side ()) e)), fun _ => by
    simpa only [Function.leftInverse_invFun (Surface.IdealTriangulation.side_unit_injective τ) _]
      using k.2 f⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The homomorphism of algebras from the balanced Chekhov–Fock algebra of the ideal
triangulation `lam` to the tensor product over `R`, indexed by the faces of `lam`, of copies of
the balanced Chekhov–Fock algebra of the triangle `τ`: it sends the Weyl ordered monomial with
balanced exponent `k` to the tensor product, over the faces `f`, of the Weyl ordered monomials
whose exponents are the weights of `k` on the faces, `Skein.IsStatedQuantumTrace.faceWeight`.

So the generator of an edge contributes the generator of a side of a triangle in the factor of
every face that has the edge as a side; for an interior edge these are two factors, or one
factor twice.  The homomorphism is injective: through it the balanced Chekhov–Fock algebra of
`lam` is a subalgebra of the tensor product of those of its faces. -/
noncomputable def faceHom {R : Type*} [CommRing R] (w : Rˣ) {S D : Type*} [TopologicalSpace S]
    [TopologicalSpace D] {F E : Type*} [Fintype F] (lam : Surface.IdealTriangulation S F E)
    (τ : Surface.IdealTriangulation D Unit (Fin 3)) :
    ChekhovFock.balanced w lam.side →ₐ[R] ⨂[R] _ : F, ChekhovFock.balanced w τ.side :=
  (QuantumTorus.lift
      (fun k => PiTensorProduct.tprod R fun f =>
        (⟨ChekhovFock.monomial w τ.side (faceWeight lam τ f k : Fin 3 → ℤ),
          ChekhovFock.monomial_mem_balanced w τ.side (faceWeight lam τ f k).2⟩ :
            ChekhovFock.balanced (R := R) w τ.side))
      (ChekhovFock.tprod_monomial_mul w (faceWeight lam τ) fun a b =>
        Surface.sum_edgeForm_unit lam.side τ.side
          (Surface.IdealTriangulation.side_unit_injective τ) a b)
      (ChekhovFock.tprod_monomial_zero w (faceWeight lam τ)) :
    QuantumTorus R w (((Surface.edgeForm lam.side).compl₂
      (Surface.balancedExponents lam.side).subtype).comp
        (Surface.balancedExponents lam.side).subtype) →ₐ[R] _).comp
    (QuantumTorus.latticeEquiv w (Surface.edgeForm lam.side)
      (Surface.balancedExponents lam.side)).symm.toAlgHom

/-- The function `t`, from the stated tangles of the ideal triangle `D` to the Chekhov–Fock
algebra of its triangulation `τ`, takes the values of the *quantum trace of the triangle* on the
corner arcs.  That is: if the stated tangle `K` is a vertical arc that goes from a point of the
side `k + 1` of the triangle, where its state is `ε₁`, to a point of the side `k`, where its
state is `ε₂`, then `t K` is `Skein.IsQuantumTrace.cornerValue`: it is `0` if
`(ε₁, ε₂) = (-, +)`, and otherwise the Weyl ordered monomial whose exponent is `ε₁` at the edge
of the side `k + 1` and `ε₂` at the edge of the side `k`, the states being used as the exponents
`1` and `-1`.

The sides `0, 1, 2` follow each other counterclockwise, so such an arc turns around the vertex
`k + 1`, and its two ends are met in the order `k + 1`, `k` when the boundary is run through
against its orientation.  For the states `(+, +)` the value is the monomial with exponent `1` on
two sides and `0` on the third, and for `(-, -)` its inverse. -/
def TriangleValues {R : Type*} [CommRing R] (w : Rˣ) {D : Type*} [TopologicalSpace D]
    [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D]
    (τ : Surface.IdealTriangulation D Unit (Fin 3))
    (t : StatedSurfaceTangle (𝓡∂ 2) D → ChekhovFock R w τ.side) : Prop :=
  ∀ (K : StatedSurfaceTangle (𝓡∂ 2) D) (p₁ p₂ : D × ℝ) (ε₁ ε₂ : ℤˣ) (k : Fin 3),
    K.IsVerticalArc p₁ p₂ ε₁ ε₂ → p₁.1 ∈ τ.edgeSet (τ.side () (k + 1)) →
    p₂.1 ∈ τ.edgeSet (τ.side () k) → t K = IsQuantumTrace.cornerValue w τ.side () k ε₁ ε₂

end IsStatedQuantumTrace

/-- The algebra homomorphism `TrS`, from the stated skein algebra of the oriented surface `S`
with the ideal triangulation `lam` to the balanced Chekhov–Fock algebra of `lam`, is the
*quantum trace* of `(S, lam)`, read on the ideal triangle `(D, τ)`, at `A = w⁻²` with square root
`w⁻¹`: there are

* the triangular decomposition `ρ` for `lam` (`Skein.IsTriangularDecomposition`), and
* a homomorphism `trT` on the triangle sending an arc from the side `k + 1`, with state `ε₁`, to
  the side `k`, with state `ε₂`, to `0` if `(ε₁, ε₂) = (-, +)`, else to the Weyl ordered monomial
  `[Z_{k+1} ^ ε₁ Z_k ^ ε₂]`,

such that `faceHom`, `[Z ^ k] ↦ ⊗_f [Z ^ (k on f)]`, sends `TrS x` to the image of `ρ x` under
the tensor power of `trT`.

The order of products is that of the sources.  `StatedSkein` puts the first factor on top, as
the survey; Bonahon–Wong put it below (their p. 10), so a homomorphism from the opposite of
`StatedSkein` to their Chekhov–Fock algebra keeps their order, and read in the survey's torus,
each monomial going to itself, it keeps the survey's.  It is a quantum trace exactly when, so
read, it is the one of Definition 3.10
(`ReducedTraceSanity.isStatedQuantumTrace_iff_surveyDefinition`).

See more: korinman-stated-skein-survey p.20
See more: karuo-korinman-semi-weight p.7
See more: bonahon-wong-quantum-traces p.14
Convention: the Chekhov–Fock algebra is Bonahon–Wong's, the opposite of the survey's torus, so `TrS`, `trT` are read on opposite algebras, keeping the survey's order in its torus; (α_i)_{εε′} has ε on e_{i+2}, as theirs; faces are read on one copy; the value at (+, -), left out in the survey, is theirs. -/
def IsStatedQuantumTrace {R : Type*} [CommRing R] (w : Rˣ) {S D : Type u} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace D]
    [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D]
    {o : Manifold.Orientation (𝓡∂ 2) S} (o' : Manifold.Orientation (𝓡∂ 2) D)
    {F : Type v} {E : Type t} [Fintype F] (lam : Surface.IdealTriangulation S F E)
    (τ : Surface.IdealTriangulation D Unit (Fin 3))
    (TrS : (StatedSkein o R w⁻¹)ᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced w lam.side)) : Prop :=
  ∃ (ρ : StatedSkein o R w⁻¹ →ₐ[R] ⨂[R] _ : F, StatedSkein o' R w⁻¹)
    (trT : (StatedSkein o' R w⁻¹)ᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced w τ.side)),
    IsTriangularDecomposition lam τ ρ ∧
    IsStatedQuantumTrace.TriangleValues w τ
      (fun K => (trT (op (StatedSkein.mk o' R w⁻¹ K)) : ChekhovFock R w τ.side)) ∧
    ∀ x : StatedSkein o R w⁻¹, IsStatedQuantumTrace.faceHom w lam τ (TrS (op x)) =
      PiTensorProduct.map (fun _ => trT.toLinearMap ∘ₗ (opLinearEquiv R).toLinearMap) (ρ x)

end Skein
