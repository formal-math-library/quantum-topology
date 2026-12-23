/-
The quantum torus frame of the reduced SLn skein algebra of ideal triangles.
-/
import Canon.FurtherTheorems.SLnQuantumTrace
import Canon.QuantumTrace.SLn.TriangleMap.Basic.Trace

/-!
# The quantum torus frame of ideal triangles

Lê and Yu find a quantum torus inside the reduced `SLₙ` skein algebra of the ideal triangle: one
element `γ_v` for each small vertex `v`, a product of two quantum minors of arcs around corners.

## Main definitions

* `FurtherTheorems.SLnQuantumTrace.frame`: the elements `γ_v`.
-/

open scoped Manifold ContDiff
open Surface Skein QuantumGroup

noncomputable section

namespace FurtherTheorems.SLnQuantumTrace

variable {D : Type*} [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
  [IsManifold (𝓡∂ 2) ∞ D] {o : Manifold.Orientation (𝓡∂ 2) D} {n : ℕ} {F E : Type*}
  {R : Type*} [CommRing R] {τ : IdealTriangulation D F E}

/-- The coordinates of a small vertex, read from the corner `a` on. -/
theorem sum_coordinates (a : Fin 3) (v : SmallVertex n) :
    (v.1 a : ℕ) + v.1 (a + 2) + v.1 (a + 1) = n := by
  have := v.2
  fin_cases a <;> simp <;> omega

/-- **The quantum torus frame** of an ideal triangle `f`, at `q^(1/(2n)) = w^n`: the element
`γ_ijk = q^(-jk/(2n)) M₂(j) M₁(i, k)` of the reduced `SLₙ` skein algebra, for `i`, `j`, `k` counted
at the corners `a`, `a + 2`, `a + 1`.  Here `M₂(j)` is the quantum minor of the arcs around the
corner `a + 2` with the `j` highest states at both ends, and `M₁(i, k)` that of the reverse arcs
around the corner `a` with the states `i + 1, …, i + k` at the tails and the `k` highest at the
heads. -/
def frame (hτ : τ.IsSmooth (𝓡∂ 2) o)
    (hinj : Function.Injective fun p : F × Fin 3 => τ.side p.1 p.2) (f : F) (w : Rˣ) (a : Fin 3)
    (i j k : ℕ) (h : i + j + k = n) : ReducedSLnSkein n o R (w ^ n) :=
  .ofStated n o R (w ^ n) (((w ^ (n * j * k))⁻¹ : Rˣ) •
    (qdet (w ^ (2 * n ^ 2))⁻¹ (fun r c : Fin j => FurtherNotions.TriangleTrace.forwardArc hτ hinj f
        (w ^ n) (a + 2) ⟨i + k + r, by omega⟩ ⟨i + k + c, by omega⟩) *
      qdet (w ^ (2 * n ^ 2))⁻¹ fun r c : Fin k => FurtherNotions.TriangleTrace.reverseArc hτ hinj f
        (w ^ n) a ⟨i + j + c, by omega⟩ ⟨i + r, by omega⟩))

end FurtherTheorems.SLnQuantumTrace
