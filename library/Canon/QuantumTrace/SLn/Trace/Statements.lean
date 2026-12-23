/-
Statement: existence of Lê and Yu's SLn quantum trace.
-/
import Canon.QuantumTrace.SLn.Trace
import Canon.Surface.PuncturedBordered

/-!
# Existence of the `SLₙ` quantum trace: statement

The existence of the splitting homomorphisms of the stated `SLₙ` skein algebras and of a quantum
trace compatible with them.
-/

open scoped Manifold ContDiff

universe u v t

namespace Skein

/-- **Existence of the Lê–Yu `SLₙ` quantum trace.**  Let `n ≥ 2`, let `R` be a commutative domain
and `w` a unit of `R`; `w^n` is `q^(1/(2n))` in the skein relations.  Cutting a punctured bordered
surface along an ideal arc has a unique Lê–Sikora splitting homomorphism, and there is a family
of unital algebra homomorphisms from the stated `SLₙ` skein algebras of the triangulated surfaces
to their `n`-th root Fock–Goncharov tori which is compatible with cutting along interior edges
and is the triangle map on an ideal triangle.

Catalogue: qt-thm-w-existence-of-the-leyu-sl-n-quantum-trace

Convention: surfaces and triangulations are smooth; the family is given on all smooth oriented surfaces with a smooth ideal triangulation, self-folded triangles allowed; x_u x_v = w^(2 Q(u,v)) x_v x_u for Lê and Yu's matrix Q, twice the Fock–Goncharov exchange matrix.
First proved or stated (we believe): Bonahon, Wong (2011), Quantum traces for representations of surface groups in SL2(C) [n = 2]; Kim (2020), SL3-laminations as bases for PGL3 cluster varieties for surfaces [n = 3]; Lê, Yu (2023), Quantum traces for SL_n-skein algebras [general n]. -/
theorem exists_slnQuantumTrace {n : ℕ} (hn : 2 ≤ n) {R : Type*} [CommRing R] [IsDomain R]
    (w : Rˣ) :
    (∀ (S S₀ : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [IsManifold (𝓡∂ 2) ∞ S]
      [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
      [IsManifold (𝓡∂ 2) ∞ S₀]
      (o : Manifold.Orientation (𝓡∂ 2) S) (o₀ : Manifold.Orientation (𝓡∂ 2) S₀)
      (a b : Set S₀) (pr : S₀ → S), Surface.IsPuncturedBordered o →
      Surface.IsEdgeGluing o₀ o a b pr →
      ∃! θ : StatedSLnSkein n o R (w ^ n) →ₐ[R] StatedSLnSkein n o₀ R (w ^ n),
        StatedSLnSkein.IsSplittingHom a b pr θ) ∧
    ∃ Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
        (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
        lam.IsSmooth (𝓡∂ 2) o →
          (StatedSLnSkein n o R (w ^ n) →ₐ[R] FockGoncharovTorus R w lam n),
      IsSLnQuantumTrace n w Tr := sorry

end Skein
