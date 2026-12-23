import Canon.QuantumTrace.HiattChange
import Canon.QuantumTrace.Trace
import Canon.Surface.PuncturedBordered

/-!
# Naturality of the quantum trace under change of ideal triangulation

The quantum trace homomorphisms of Bonahon and Wong for the various ideal triangulations of a
surface are intertwined by the coordinate changes of Hiatt between the square root fraction
algebras of the triangulations.

The surfaces are smooth surfaces modelled on the half-plane, with an orientation and smooth
ideal triangulations compatible with it; a punctured surface, with or without boundary, is a
compact oriented surface minus finitely many points, in the sense of
`Surface.IsPuncturedBordered`.  The parameter `w`, the `ω` of the source, is a nonzero complex
number and the skein algebras are taken at `A = w⁻²`.
-/

open scoped Manifold ContDiff
open MulOpposite

universe u v t

namespace Skein

/-- **Naturality of the quantum trace under change of ideal triangulation** (Bonahon–Wong,
*Quantum traces*, Theorem 2 and Theorem 28).  For a nonzero complex number `w` and `A = w⁻²`,
the quantum trace homomorphisms for the various ideal triangulations of a surface are
intertwined by the coordinate changes of Hiatt.  Precisely, three things hold.  There is a
quantum trace family for the parameter `w`, in the sense of `Skein.IsQuantumTrace`.  For any two
ideal triangulations `lam` and `lam'` of an oriented punctured surface `S`, with or
without boundary, in the sense of `Surface.IsPuncturedBordered`, there is a coordinate change of
Hiatt from the square root fraction algebra of `lam'` onto that of `lam`, in the sense of
`Skein.IsHiattChange`.  And for every quantum trace family `Tr`, every such coordinate change
`θ` and every element `x` of the skein algebra of `S` at `A`, the image of `x` under the quantum
trace of `lam'`, a Laurent polynomial, is an element `y` of the square root fraction algebra of
`lam'`, and the isomorphism `θ` sends it to the image of `x` under the quantum trace of `lam`.
The faces and the edges of the two triangulations are indexed by the same sets.

Catalogue: qt-thm-naturality-of-the-bonahon-wong-quantum-trace-map-under-coord

First proved or stated (we believe): Bonahon, Wong (2011), Quantum traces for representations of surface groups in SL2(C); Hiatt (2010), Quantum traces in quantum Teichmüller theory.
See more: bonahon-wong-quantum-traces p.3
See more: bonahon-wong-quantum-traces p.2
See more: bonahon-wong-quantum-traces p.35

Convention: the quantum trace is the member of a quantum trace family, which exists and is unique; the punctured surface need not be connected; the skein algebra is that of stated tangles with the opposite stacking product; a Laurent polynomial `P` is read as the fraction `OreLocalization.numeratorRingHom P`.
-/
theorem exists_isQuantumTrace_isHiattChange_apply (w : ℂˣ) :
    (∃ Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
        (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
        lam.IsSmooth (𝓡∂ 2) o →
          ((CoarseStatedSkein o ℂ (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[ℂ]
            ↥(ChekhovFock.balanced w lam.side)),
      IsQuantumTrace w Tr) ∧
    (∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
        (F : Type v) (E : Type t) [Fintype F] [DecidableEq F] [DecidableEq E]
        (lam lam' : Surface.IdealTriangulation S F E),
        Surface.IsPuncturedBordered o → lam.IsSmooth (𝓡∂ 2) o → lam'.IsSmooth (𝓡∂ 2) o →
        ∃ θ : ↥(ChekhovFock.balancedFraction w lam'.side) ≃ₐ[ℂ]
            ↥(ChekhovFock.balancedFraction w lam.side), IsHiattChange w lam lam' θ) ∧
    ∀ Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
        (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
        lam.IsSmooth (𝓡∂ 2) o →
          ((CoarseStatedSkein o ℂ (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[ℂ]
            ↥(ChekhovFock.balanced w lam.side)),
      IsQuantumTrace w Tr →
      ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
        (F : Type v) (E : Type t) [Fintype F] [DecidableEq F] [DecidableEq E]
        (lam lam' : Surface.IdealTriangulation S F E) (h : lam.IsSmooth (𝓡∂ 2) o)
        (h' : lam'.IsSmooth (𝓡∂ 2) o)
        (θ : ↥(ChekhovFock.balancedFraction w lam'.side) ≃ₐ[ℂ]
          ↥(ChekhovFock.balancedFraction w lam.side)),
        Surface.IsPuncturedBordered o → IsHiattChange w lam lam' θ →
        ∀ x : (CoarseStatedSkein o ℂ (w⁻¹ ^ 2))ᵐᵒᵖ,
          ∃ y : ↥(ChekhovFock.balancedFraction w lam'.side),
            (y : QuantumTorus.FractionField ℂ w (Surface.edgeForm lam'.side)) =
                OreLocalization.numeratorRingHom
                  (R := QuantumTorus ℂ w (Surface.edgeForm lam'.side))
                  (Tr S o F E lam' h' x : ChekhovFock ℂ w lam'.side) ∧
              (θ y : QuantumTorus.FractionField ℂ w (Surface.edgeForm lam.side)) =
                OreLocalization.numeratorRingHom
                  (R := QuantumTorus ℂ w (Surface.edgeForm lam.side))
                  (Tr S o F E lam h x : ChekhovFock ℂ w lam.side) := sorry

end Skein
