/-
The defining properties of Lê and Yu's SLn quantum trace.
-/
import Canon.QuantumTrace.SLn.Trace.Triangle
import Canon.Skein.SLn.Splitting
import Canon.Surface.IdealTriangulation.Smooth

/-!
# The `SLₙ` quantum trace

A quantum trace is a family of algebra maps, one for each triangulated surface, from the stated
`SLₙ` skein algebra to the Fock–Goncharov quantum torus, compatible with cutting along the edges
and equal to the quantum trace of ideal triangles on a disjoint union of triangles.

## Main definitions

* `Skein.IsSLnQuantumTrace n w Tr`: `Tr` is a quantum trace at `q^(1/(2n)) = w^n`.
-/

open scoped Manifold ContDiff

noncomputable section

universe u v t

namespace Skein

/-- **A Lê–Yu `SLₙ` quantum trace.**  The family `Tr` gives to each smooth oriented surface with a
smooth ideal triangulation `lam` an algebra homomorphism from its stated `SLₙ` skein algebra at
`q^(1/(2n)) = w^n` to its `n`-th root Fock–Goncharov torus at `w`, such that:

* it is compatible with cutting: when `S` is obtained from `S₀` by gluing two boundary edges by
  `pr`, and `pr` carries each face of `lam₀` to the same face of `lam`, so that `S₀` is `S` cut
  along an interior edge of `lam`, the splitting homomorphism followed by the trace of `lam₀` is
  the trace of `lam` followed by the cutting map of the tori;
* `n ≥ 2`, and on a disjoint union of ideal triangles, a triangulation none of whose sides are
  glued, it is the passage to the reduced skein algebra followed by the quantum trace of the
  triangles (`FurtherTheorems.SLnQuantumTrace.triangleTrace`).

The source defines the trace of a surface by the cuttings along all edges followed by the trace of
the triangles.  That the two clauses say the same is proved among the tests only, for surfaces in
the lowest universe.

See more: le-yu-quantum-traces-sl p.72
See more: le-yu-quantum-traces-sl p.73
Convention: SL₁ is trivial and left out; on the whole stated algebra and torus, bad arcs to 0; smooth, maybe disconnected; all surfaces at once: (1), (2) are equivalent to display eq-rdtrX-def, cuttings along all edges then triangle maps (tested), so a family is a predicate; its existence, and (3), are theorems -/
def IsSLnQuantumTrace (n : ℕ) {R : Type*} [CommRing R] (w : Rˣ)
    (Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
      (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
      lam.IsSmooth (𝓡∂ 2) o →
        (StatedSLnSkein n o R (w ^ n) →ₐ[R] FockGoncharovTorus R w lam n)) : Prop :=
  (∀ (S S₀ : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [IsManifold (𝓡∂ 2) ∞ S]
      [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
      [IsManifold (𝓡∂ 2) ∞ S₀]
      (o : Manifold.Orientation (𝓡∂ 2) S) (o₀ : Manifold.Orientation (𝓡∂ 2) S₀)
      (F : Type v) (E E₀ : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E)
      (lam₀ : Surface.IdealTriangulation S₀ F E₀)
      (h : lam.IsSmooth (𝓡∂ 2) o) (h₀ : lam₀.IsSmooth (𝓡∂ 2) o₀) (a b : Set S₀) (pr : S₀ → S)
      (hpr : ∀ f x, pr (lam₀.faceMap f x) = lam.faceMap f x)
      (θ : StatedSLnSkein n o R (w ^ n) →ₐ[R] StatedSLnSkein n o₀ R (w ^ n)),
      StatedSLnSkein.IsSplittingHom a b pr θ →
        (Tr S₀ o₀ F E₀ lam₀ h₀).comp θ =
          (FockGoncharovTorus.cutting w hpr n).comp (Tr S o F E lam h)) ∧
  ∃ hn : 2 ≤ n, ∀ (D : Type u) [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
    [IsManifold (𝓡∂ 2) ∞ D] (o : Manifold.Orientation (𝓡∂ 2) D)
    (F : Type v) (E : Type t) [Fintype F] (τ : Surface.IdealTriangulation D F E)
    (hτ : τ.IsSmooth (𝓡∂ 2) o) (hinj : Function.Injective fun p : F × Fin 3 => τ.side p.1 p.2)
    (x : StatedSLnSkein n o R (w ^ n)),
      Tr D o F E τ hτ x =
        FurtherTheorems.SLnQuantumTrace.triangleTrace hn w hτ hinj (.ofStated n o R (w ^ n) x)

end Skein
