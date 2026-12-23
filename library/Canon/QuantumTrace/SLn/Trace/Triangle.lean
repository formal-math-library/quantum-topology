/-
The quantum trace of ideal triangles for SLn.
-/
import Canon.Lemmas.FurtherTheorems.SLnQuantumTrace.TriangleTrace

/-!
# The quantum trace of ideal triangles

Lê and Yu's quantum trace of the ideal triangle maps the reduced `SLₙ` skein algebra to the balanced
Fock–Goncharov algebra.  It sends the elements of the quantum torus frame to monomials.

## Main definitions

* `FurtherTheorems.SLnQuantumTrace.triangleTrace`: the quantum trace of one or several triangles.
-/

open scoped Manifold ContDiff
open Surface Skein

noncomputable section

namespace FurtherTheorems.SLnQuantumTrace

variable {D : Type*} [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
  [IsManifold (𝓡∂ 2) ∞ D] {o : Manifold.Orientation (𝓡∂ 2) D} {n : ℕ} {F E : Type*} [Fintype F]
  {R : Type*} [CommRing R] {τ : IdealTriangulation D F E}

/-- **Lê and Yu's quantum trace of the ideal triangle.**  Let `n ≥ 2` and `q^(1/(2n)) = w^n`.  The
triangulation `τ` cuts the oriented surface `D` smoothly into ideal triangles none of whose sides
are glued, so `D` is an ideal triangle, or a disjoint union of several.  There is exactly one
algebra homomorphism from the reduced `SLₙ` skein algebra of `D` to the balanced Fock–Goncharov
algebra of `τ` that sends the element `γ_v` of the quantum torus frame of each triangle `f`, read at
any corner `a`, to the monomial `x^K(v, ·)`, for every small vertex `v`.  This is it.

See more: le-yu-quantum-traces-sl p.57
See more: le-yu-quantum-traces-sl p.58
See more: le-yu-quantum-traces-sl p.55
Convention: several disjoint triangles have one trace together; the corners v₁, v₂, v₃ are a, a + 2, a + 1, for each corner a, as the frame is invariant under rotations; γ_ijk is q^(-jk/(2n)) M₂(j) M₁(i, k), to which the Lemma of p.58 says that it is equal. -/
def triangleTrace (hn : 2 ≤ n) (w : Rˣ) (hτ : τ.IsSmooth (𝓡∂ 2) o)
    (hinj : Function.Injective fun p : F × Fin 3 => τ.side p.1 p.2) :
    ReducedSLnSkein n o R (w ^ n) →ₐ[R] balanced w τ n :=
  (show ∃! ψ : ReducedSLnSkein n o R (w ^ n) →ₐ[R] balanced w τ n,
      ∀ (f : F) (a : Fin 3) (v : SmallVertex n),
        (ψ (frame hτ hinj f w a (v.1 a) (v.1 (a + 2)) (v.1 (a + 1)) (sum_coordinates a v)) :
          FockGoncharovTorus R w τ n) = QuantumTorus.e w (τ.nForm n)
            (triangleExponent τ f (FurtherNotions.TriangleTrace.matrixK fun m => v.1 m)) from
    existsUnique_triangleTrace hn w hτ hinj).choose

end FurtherTheorems.SLnQuantumTrace
