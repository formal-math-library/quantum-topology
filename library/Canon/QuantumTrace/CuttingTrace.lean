/-
Lê's cutting-based quantum trace of a triangulated surface.
-/
import Canon.QuantumTrace.ReducedTrace
import Canon.Skein.Splitting
import Canon.Skein.StatedAlgebra
import Canon.Lemmas.FurtherTheory.CuttingTriangle
import Canon.Lemmas.QuantumTrace.FaceTrace
import Canon.Lemmas.QuantumTrace.StatedTraceExists

/-!
# Lê's cutting-based quantum trace

Lê reads the quantum trace off the triangular decomposition of the stated skein algebra.  The
stated skein algebra of the ideal triangle maps to the quantum torus on its three edges by an
explicit homomorphism `φ`; a triangular decomposition `ρ` followed by the tensor power of `φ` is
the cutting trace `κ`, with values in the tensor product `Y(F̃)` of the quantum tori of the
triangles, one for each face.  The Chekhov–Fock algebra of the triangulation maps to the same
tensor product, every edge going to the Weyl normalised product of the edges of the triangles
that lie over it.

With `q^(1/2) = w⁻¹` the quantum torus of a triangle with the edges `a, b, c`, counterclockwise,
is the Chekhov–Fock algebra at `w`: `y_a y_b = q y_b y_a`, and cyclically.

## Main definitions

* `Skein.cuttingTriangleMap w hτ`: Lê's homomorphism `φ` of the triangle.
* `Skein.cuttingTrace w h hτ`: the cutting trace `κ = (⊗ φ) ∘ ρ` of a triangulated surface, `ρ`
  its triangular decomposition.
* `Skein.ChekhovFock.toFaceTori w lam τ`: the map `Y(Δ) → Y(F̃)`.
-/

open scoped Manifold ContDiff TensorProduct
open MulOpposite

noncomputable section

universe u v

namespace Skein

variable {R : Type*} [CommRing R] {D : Type u} [TopologicalSpace D]
  [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D]
  {o' : Manifold.Orientation (𝓡∂ 2) D} {τ : Surface.IdealTriangulation D Unit (Fin 3)}

/-- **Lê's homomorphism `φ` of the ideal triangle.**  Let `D` be an ideal triangle whose sides
`0, 1, 2` follow each other counterclockwise, let `q^(1/2) = w⁻¹`, and let `Y(T)` be the
Chekhov–Fock algebra at `w`, in which the edges `a`, `b` of the sides `k`, `k + 1` satisfy
`y_a y_b = q y_b y_a`.  Then `φ` is the only algebra map from the stated skein algebra of `D`,
with the first factor of a product below, to `Y(T)` such that, for every `k`, the class of a
vertical arc from the side `k + 1`, with the state `ε`, to the side `k`, with the state `ε'`,
goes to `0` if `(ε, ε') = (-, +)` and to the Weyl normalised product `[y_(k+1)^ε y_k^ε']`
otherwise (`Skein.IsStatedQuantumTrace.TriangleValues`).  With `a, b, c` for the sides `0, 1, 2`
the arc `α` of the source runs from `c` to `b`, and the rotation gives `β` and `γ`.

The type says this, and that with the first factor above there is such a map only if `q = 1`, and
that it is `φ`.

See more: le-triangular p.26
See more: le-triangular p.27
See more: bonahon-wong-quantum-traces p.10
Convention: sources differ on the product (Bonahon–Wong: first factor below; Lê: above). Theirs is taken: with Lê's, (55) in the printed counterclockwise Y(T) is no algebra map unless q² = 1, as his (41) gives β(++)α(++) = qαβ but Y(T) gives q⁻¹. So the domain is the opposite of `StatedSkein`. -/
def cuttingTriangleMap (w : Rˣ) (hτ : τ.IsSmooth (𝓡∂ 2) o') :
    {φ : (StatedSkein o' R w⁻¹)ᵐᵒᵖ →ₐ[R] ChekhovFock R w τ.side //
      (∀ ψ : (StatedSkein o' R w⁻¹)ᵐᵒᵖ →ₐ[R] ChekhovFock R w τ.side,
        IsStatedQuantumTrace.TriangleValues w τ (fun K => ψ (op (StatedSkein.mk o' R w⁻¹ K))) ↔
          ψ = φ) ∧
      ∀ ψ : StatedSkein o' R w⁻¹ →ₐ[R] ChekhovFock R w τ.side,
        IsStatedQuantumTrace.TriangleValues w τ (fun K => ψ (StatedSkein.mk o' R w⁻¹ K)) →
          w ^ 2 = 1 ∧ ∀ x, ψ x = φ (op x)} :=
  ⟨Classical.choose (existsUnique_algHom_op_cornerValue w hτ),
    FurtherTheory.triangleValues_choose w hτ⟩

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {F : Type v}

/-- A smooth ideal triangulation has exactly one triangular decomposition, with the faces read on
a given smooth triangle. -/
theorem existsUnique_isTriangularDecomposition {E : Type*} (r : Rˣ)
    {lam : Surface.IdealTriangulation S F E} (h : lam.IsSmooth (𝓡∂ 2) o)
    (hτ : τ.IsSmooth (𝓡∂ 2) o') :
    ∃! ρ : StatedSkein o R r →ₐ[R] ⨂[R] _ : F, StatedSkein o' R r,
      IsTriangularDecomposition lam τ ρ := by
  have := lam.finite_faces
  have := Fintype.ofFinite F
  obtain ⟨ρ, hρ⟩ := exists_isTriangularDecomposition_of_isSmooth R r hτ h
  exact ⟨ρ, hρ, fun ρ' hρ' => hρ'.eq hρ⟩

/-- **Lê's cutting-based quantum trace** `κ = (⊗ φ) ∘ ρ`: for a smooth ideal triangulation `lam`
of the surface `S`, the algebra map from the stated skein algebra of `S` to the tensor product
over the faces `Y(F̃)` of the quantum tori of the triangles that is the triangular decomposition
`ρ` of `lam`, the only map with `Skein.IsTriangularDecomposition`, followed by the tensor power of
`Skein.cuttingTriangleMap`; the faces are read on one triangle.

See more: le-triangular p.26
See more: bonahon-wong-quantum-traces p.10
See more: bonahon-wong-quantum-traces p.14
Convention: sources differ on the product: skeins are multiplied as by Bonahon–Wong, first factor below, as for φ (with Lê's, φ needs q² = 1), so that κ is an algebra map into the printed Y(F̃); the surfaces and triangulations are smooth, and the faces are read on one triangle. -/
def cuttingTrace {E : Type*} (w : Rˣ) {lam : Surface.IdealTriangulation S F E}
    (h : lam.IsSmooth (𝓡∂ 2) o) (hτ : τ.IsSmooth (𝓡∂ 2) o') :
    (StatedSkein o R w⁻¹)ᵐᵒᵖ →ₐ[R] ⨂[R] _ : F, ChekhovFock R w τ.side :=
  AlgHom.ofLinearMap
    (PiTensorProduct.map (fun _ : F =>
      (cuttingTriangleMap w hτ).1.toLinearMap ∘ₗ (opLinearEquiv R).toLinearMap) ∘ₗ
        (Classical.choose (existsUnique_isTriangularDecomposition (R := R) w⁻¹ h hτ :
          ∃! ρ : StatedSkein o R w⁻¹ →ₐ[R] ⨂[R] _ : F, StatedSkein o' R w⁻¹,
            IsTriangularDecomposition lam τ ρ)).toLinearMap ∘ₗ
          (opLinearEquiv R).symm.toLinearMap)
    (by
      change PiTensorProduct.map _ (Classical.choose
        (existsUnique_isTriangularDecomposition (R := R) w⁻¹ h hτ) 1) = 1
      rw [map_one, PiTensorProduct.one_def, PiTensorProduct.map_tprod, PiTensorProduct.one_def]
      exact congrArg _ (funext fun _ => map_one (cuttingTriangleMap w hτ).1))
    (fun x y => by
      change PiTensorProduct.map _ (Classical.choose
        (existsUnique_isTriangularDecomposition (R := R) w⁻¹ h hτ) (unop (x * y))) = _
      rw [unop_mul, map_mul]
      exact PiTensorProduct.map_mul_of_forall_map_mul_eq _
        (fun a b => map_mul (cuttingTriangleMap w hτ).1 (op b) (op a)) _ _)

/-- **The map `Y(Δ) → Y(F̃)`**: the algebra map from the Chekhov–Fock algebra of the ideal
triangulation `lam` to the tensor product, over its faces, of the quantum torus of the triangle
`τ` that sends the Weyl normalised monomial with exponent `k` to the tensor product of the
monomials with the exponents that `k` gives on the sides of the faces.  Thus the generator of an
edge with one side over it goes to the generator of that side, and that of an edge with two sides
over it to their Weyl normalised product.  It is injective, so that the Chekhov–Fock algebra of
`lam` is a subalgebra of the tensor product.

See more: le-triangular p.27
Convention: the tensor product is a tensor power of the quantum torus of one triangle, indexed by the faces; every face reads its sides on that triangle in their counterclockwise order. -/
def ChekhovFock.toFaceTori {S D : Type*} [TopologicalSpace S] [TopologicalSpace D]
    {F E : Type*} [Fintype F] (w : Rˣ) (lam : Surface.IdealTriangulation S F E)
    (τ : Surface.IdealTriangulation D Unit (Fin 3)) :
    ChekhovFock R w lam.side →ₐ[R] ⨂[R] _ : F, ChekhovFock R w τ.side :=
  ChekhovFock.faceSplit w lam.side (Surface.IdealTriangulation.side_unit_injective τ)

end Skein
