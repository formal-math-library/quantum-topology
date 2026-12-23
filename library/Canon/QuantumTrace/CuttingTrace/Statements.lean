/-
Statement: Lê's cutting-based quantum trace equals the quantum trace of Bonahon and Wong.
-/
import Canon.QuantumTrace.CuttingTrace
import Canon.QuantumTrace.Trace
import Canon.Surface.IdealTriangle
import Canon.Surface.PuncturedBordered

/-!
# The cutting-based quantum trace: statement

Lê's theorem that the triangular decomposition followed by the homomorphisms of the triangles
gives, on the skein algebra of Bonahon and Wong, their quantum trace.
-/

open scoped Manifold ContDiff TensorProduct
open MulOpposite

universe u v t

namespace Skein

/-- **Lê's cutting-based quantum trace equals the quantum trace of Bonahon and Wong** (Lê,
*Triangular decomposition of skein algebras*, Theorem 5.2).  Let `R` be a commutative ring and
`w` a unit of `R`, with `q^(1/2) = w⁻¹`.  There is a quantum trace of Bonahon and Wong over `R`
(`Skein.IsQuantumTrace`), and for every quantum trace `Tr`, every punctured bordered surface `S`
with an ideal triangulation `lam` and every ideal triangle `D`, parametrised by `τ`, on which the
faces are read: the composite of the natural map `ι` from Bonahon and Wong's stated skein algebra
to Lê's (`Skein.StatedSkein.ofTangleSkein`) with the cutting trace `κ = (⊗ φ) ∘ ρ`
(`Skein.cuttingTrace`) is `Tr`, read in `Y(F̃)` through `Y(Δ) → Y(F̃)`
(`Skein.ChekhovFock.toFaceTori`).

Catalogue: qt-thm-w-for-n-2-le-s-cutting-based-quantum-trace-equals

Convention: skein algebras take the first factor below (Bonahon–Wong), opposite to stacking above, since only then does φ respect the printed relations of Y(T), a, b, c counterclockwise; the quantum trace is any family with Bonahon–Wong's defining properties, asserted to exist over R; smooth triangulations.
First proved or stated (we believe): Lê (2018), Triangular decomposition of skein algebras [agreement of the two traces]; Bonahon, Wong (2011), Quantum traces for representations of surface groups in SL2(C) [existence of the quantum trace]. -/
theorem cuttingTrace_eq_quantumTrace {R : Type*} [CommRing R] (w : Rˣ) :
    (∃ Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
        (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
        lam.IsSmooth (𝓡∂ 2) o →
          ((CoarseStatedSkein o R (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced w lam.side)),
      IsQuantumTrace w Tr) ∧
    ∀ Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
        (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
        lam.IsSmooth (𝓡∂ 2) o →
          ((CoarseStatedSkein o R (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced w lam.side)),
      IsQuantumTrace w Tr →
      ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
        (D : Type u) [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
        [IsManifold (𝓡∂ 2) ∞ D] (o' : Manifold.Orientation (𝓡∂ 2) D)
        (τ : Surface.IdealTriangulation D Unit (Fin 3)) (hτ : Surface.IsIdealTriangle o' τ)
        (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E)
        (h : lam.IsSmooth (𝓡∂ 2) o),
        Surface.IsPuncturedBordered o →
        ∀ x : CoarseStatedSkein o R (w⁻¹ ^ 2),
          cuttingTrace w h hτ.2.2 (op (StatedSkein.ofTangleSkein o R w⁻¹ x)) =
            ChekhovFock.toFaceTori w lam τ
              (Tr S o F E lam h (op x) : ChekhovFock R w lam.side) := sorry

end Skein
