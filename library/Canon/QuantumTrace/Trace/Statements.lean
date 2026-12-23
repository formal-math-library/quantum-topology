/-
The quantum trace of Bonahon and Wong: existence, uniqueness and injectivity.
-/
import Canon.QuantumTrace.Trace
import Canon.Skein.Algebra
import Canon.Skein.ChekhovFock.Fraction
import Canon.Surface.PuncturedBordered
import Canon.Teichmuller.ClassicalTrace

/-!
# The quantum trace theorems of Bonahon and Wong

Statements about the quantum trace, the family of algebra homomorphisms from the skein algebras
of triangulated punctured surfaces to their balanced Chekhov–Fock algebras which is
characterised by `Skein.IsQuantumTrace`.

The surfaces are smooth surfaces modelled on the half-plane, with an orientation and a smooth
ideal triangulation compatible with it; a punctured surface is a compact oriented surface minus
finitely many points, in the sense of `Surface.IsPuncturedBordered`, and a surface without
boundary is one whose manifold boundary is empty.  The parameter `w`, the `ω` of the sources,
is a nonzero complex number and the skein algebras are taken at `A = w⁻²`.
-/

open scoped Manifold ContDiff
open MulOpposite

universe u v t

namespace Skein

/-- **The quantum trace map of Bonahon and Wong** (Bonahon–Wong, *Quantum traces*, Theorem 11;
*Representations of the Kauffman bracket skein algebra I*, Theorem 19).  For a nonzero complex
number `w` and `A = w⁻²`, there is exactly one family of algebra homomorphisms, one from the
skein algebra of stated tangles of each oriented surface `S` with an ideal triangulation `lam` to
the balanced Chekhov–Fock algebra of `lam`, which has the State Sum Property and takes the
prescribed values in the Elementary Cases, that is, which is a quantum trace in the sense of
`Skein.IsQuantumTrace`.  The boundary of `S` may be empty, and `S` need not be connected.

The skein algebra is the quotient by the skein relation and by the relation of the trivial loop
`[K ⊔ O] = -(A² + A⁻²)[K]`, as in §2 and §6.3 of *Representations I*; its Remark 5 records that
*Quantum traces* left the second relation out.  The sentence that the source adds after the
theorem, the injectivity of these homomorphisms for surfaces without boundary, is
`Skein.exists_isQuantumTrace_injective`.

Catalogue: qt-thm-quantum-trace-map-bonahon-wong

First proved or stated (we believe): Bonahon, Wong (2011), Quantum traces for representations of surface groups in SL2(C).
See more: bonahon-wong-representations-I p.16
See more: bonahon-wong-representations-I p.17
See more: bonahon-wong-quantum-traces p.14

Convention: the sources put the first factor of a product below, `Skein.CoarseStatedSkein` above: hence the opposite algebra; the skein algebra has the trivial loop relation, as in *Representations I*; the family runs over all smooth oriented surfaces with a smooth triangulation (`IsSmooth`), connected or not.
-/
theorem existsUnique_isQuantumTrace (w : ℂˣ) :
    ∃! Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
        (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
        lam.IsSmooth (𝓡∂ 2) o →
          ((CoarseStatedSkein o ℂ (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[ℂ]
            ↥(ChekhovFock.balanced w lam.side)),
      IsQuantumTrace w Tr := sorry

/-- **The quantum trace homomorphism** (Bonahon–Wong, *Representations of the Kauffman bracket
skein algebra II*, Theorem 4).  Let `S` be an oriented punctured surface without boundary, in
the sense of `Surface.IsPuncturedBordered`, with an ideal triangulation `lam`, let `w` be a
nonzero complex number and `A = w⁻²`.  Then there is an injective algebra homomorphism from the
Kauffman bracket skein algebra of `S` at `A` to the Chekhov–Fock algebra of `lam` with
parameter `w`.

The ideal triangulation makes every component of `S` noncompact of negative Euler
characteristic.

Catalogue: qt-thm-quantum-trace-homomorphism

First proved or stated (we believe): Bonahon, Wong (2011), Quantum traces for representations of surface groups in SL2(C); Bonahon, Wong (2016), Representations of the Kauffman bracket skein algebra I: Invariants and miraculous cancellations.
See more: bonahon-wong-representations-II p.5
See more: bonahon-wong-representations-II p.4

Convention: the source puts the first factor of a product below, `Skein.SkeinAlgebra` above: hence the opposite algebra; the punctured surface, a compact oriented surface minus finitely many points, need not be connected; the triangulation is smooth and compatible with the orientation (`IsSmooth`).
-/
theorem exists_injective_algHom_skeinAlgebra_chekhovFock {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    [BoundarylessManifold (𝓡∂ 2) S] [T2Space S] (o : Manifold.Orientation (𝓡∂ 2) S)
    (hS : Surface.IsPuncturedBordered o) {F E : Type*} [Fintype F]
    (lam : Surface.IdealTriangulation S F E) (hlam : lam.IsSmooth (𝓡∂ 2) o) (w : ℂˣ) :
    ∃ f : (SkeinModule (thickenedOrientation o) ℂ (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[ℂ]
        ChekhovFock ℂ w lam.side,
      Function.Injective f := sorry

/-- **Injectivity of the quantum trace** (Bonahon–Wong, *Quantum traces*, Proposition 29).  For a
nonzero complex number `w` and `A = w⁻²`, the quantum trace homomorphism of an oriented punctured
surface without boundary `S` with an ideal triangulation `lam`, from the skein algebra of `S` at
`A` to the balanced Chekhov–Fock algebra of `lam`, is injective: there is a quantum trace family,
in the sense of `Skein.IsQuantumTrace`, and in every quantum trace family all the homomorphisms
for punctured surfaces without boundary, the surfaces of `Surface.IsPuncturedBordered` whose
boundary is empty, are injective.

The skein algebra is the quotient by the skein relation and by the relation of the trivial loop
`[K ⊔ O] = -(A² + A⁻²)[K]`, as in §2 of *Representations I*; its Remark 5 records that
*Quantum traces* left the second relation out and that injectivity fails without it.  There is
only one quantum trace family, by the theorem of Bonahon and Wong, and its homomorphisms take
their values in the balanced Chekhov–Fock algebras.

Catalogue: qt-prop-injectivity-of-the-bonahon-wong-quantum-trace-map

First proved or stated (we believe): Bonahon, Wong (2011), Quantum traces for representations of surface groups in SL2(C); Bonahon, Wong (2016), Representations of the Kauffman bracket skein algebra I: Invariants and miraculous cancellations.
See more: bonahon-wong-quantum-traces p.37

Convention: the quantum trace homomorphism is a member of a quantum trace family: one exists, the claim is for every one; the punctured surface need not be connected; skein algebras have the trivial loop relation (*Representations I*, Remark 5: injectivity fails without it) and the product opposite to stacking.
-/
theorem exists_isQuantumTrace_injective (w : ℂˣ) :
    (∃ Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
        (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
        lam.IsSmooth (𝓡∂ 2) o →
          ((CoarseStatedSkein o ℂ (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[ℂ]
            ↥(ChekhovFock.balanced w lam.side)),
      IsQuantumTrace w Tr) ∧
    ∀ Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
        (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
        lam.IsSmooth (𝓡∂ 2) o →
          ((CoarseStatedSkein o ℂ (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[ℂ]
            ↥(ChekhovFock.balanced w lam.side)),
      IsQuantumTrace w Tr →
      ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [IsManifold (𝓡∂ 2) ∞ S] [BoundarylessManifold (𝓡∂ 2) S]
        (o : Manifold.Orientation (𝓡∂ 2) S) (F : Type v) (E : Type t) [Fintype F]
        (lam : Surface.IdealTriangulation S F E) (h : lam.IsSmooth (𝓡∂ 2) o),
        Surface.IsPuncturedBordered o → Function.Injective (Tr S o F E lam h) := sorry

/-- **The quantum trace theorem of Bonahon and Wong** (Bonahon–Wong, *Quantum traces*,
Theorem 1).  Let `S` be an oriented punctured surface without boundary, in the sense of
`Surface.IsPuncturedBordered`, with an ideal triangulation `lam`.  Then there is a family,
indexed by the nonzero complex numbers `w`, of algebra homomorphisms from the skein algebra of
`S` at `A = w⁻²` to the square root fraction algebra
`Skein.ChekhovFock.balancedFraction w lam.side` of the triangulation, such that

* it depends continuously on `w`: for every framed link `K` there are finitely many exponents
  `k`, not depending on `w`, and continuous functions `c k` of `w` such that the image of the
  class of `K` is the sum of the `c k w` times the Weyl ordered monomials with exponents `k`;
* for `w = 1` it is the classical trace homomorphism, in the sense of
  `Teichmuller.IsClassicalTrace`;
* the image of every element of the skein algebra is a Laurent polynomial: it is the fraction
  with denominator `1` of an element of the balanced Chekhov–Fock algebra.

The skein algebra is the quotient by the skein relation and by the relation of the trivial loop
`[K ⊔ O] = -(A² + A⁻²)[K]`, as in §2 of *Representations I*, whose Remark 5 records that
*Quantum traces* left the second relation out.

Catalogue: qt-thm-bonahon-wong-quantum-trace-map

First proved or stated (we believe): Bonahon, Wong (2011), Quantum traces for representations of surface groups in SL2(C).
See more: bonahon-wong-quantum-traces p.2
See more: bonahon-wong-quantum-traces p.1

Convention: the skein algebra is that of stated tangles, framed links as the boundary is empty, with the opposite of the stacking product and the trivial loop relation; a Laurent polynomial `P` is read in the fractions as `OreLocalization.numeratorRingHom P`; the triangulation is smooth (`IsSmooth`).
-/
theorem exists_algHom_balancedFraction_isClassicalTrace {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    [BoundarylessManifold (𝓡∂ 2) S] (o : Manifold.Orientation (𝓡∂ 2) S)
    (hS : Surface.IsPuncturedBordered o) {F E : Type*} [Fintype F] [Fintype E]
    (lam : Surface.IdealTriangulation S F E) (hlam : lam.IsSmooth (𝓡∂ 2) o) :
    ∃ Tr : ∀ w : ℂˣ, (CoarseStatedSkein o ℂ (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[ℂ]
        ↥(ChekhovFock.balancedFraction w lam.side),
      (∀ K : StatedSurfaceTangle (𝓡∂ 2) S,
        ∃ (s : Finset (E → ℤ)) (c : (E → ℤ) → ℂˣ → ℂ), (∀ k ∈ s, Continuous (c k)) ∧
          ∀ w : ℂˣ, (Tr w (op (CoarseStatedSkein.mk o ℂ _ K)) :
              QuantumTorus.FractionField ℂ w (Surface.edgeForm lam.side)) =
            ∑ k ∈ s, c k w •
              OreLocalization.numeratorRingHom (R := QuantumTorus ℂ w (Surface.edgeForm lam.side))
                (ChekhovFock.monomial w lam.side k)) ∧
      (∃ τ, Teichmuller.IsClassicalTrace o lam τ ∧
        ∀ x, (Tr 1 x : QuantumTorus.FractionField ℂ 1 (Surface.edgeForm lam.side)) =
          OreLocalization.numeratorRingHom (R := QuantumTorus ℂ 1 (Surface.edgeForm lam.side))
            (τ x : ChekhovFock ℂ 1 lam.side)) ∧
      ∀ (w : ℂˣ) (x : (CoarseStatedSkein o ℂ (w⁻¹ ^ 2))ᵐᵒᵖ),
        ∃ P ∈ ChekhovFock.balanced w lam.side,
          (Tr w x : QuantumTorus.FractionField ℂ w (Surface.edgeForm lam.side)) =
            OreLocalization.numeratorRingHom
              (R := QuantumTorus ℂ w (Surface.edgeForm lam.side)) P := sorry

/-- **Classical limit of the quantum trace** (Bonahon–Wong, *Quantum traces*, Theorem 1 and
§1).  For `w = 1`, so that `A = 1`, the quantum trace computes the traces of the holonomies of
hyperbolic metrics: it is the classical trace homomorphism.  Precisely, there is a quantum trace
family for the parameter `1`, in the sense of `Skein.IsQuantumTrace`, and for every quantum
trace family `Tr` for the parameter `1` and every oriented punctured surface without
boundary `S`, in the sense of `Surface.IsPuncturedBordered`, with an ideal triangulation `lam`, the
homomorphism of the family for `(S, lam)` is a classical trace in the sense of
`Teichmuller.IsClassicalTrace`.  That is: let a hyperbolic metric on `S` have the shear
coordinates `x` along the edges of `lam`, let `K` be a knot with vertical framing whose
projection to `S` is the immersed closed curve `γ`, and let `M` be the canonical lift to
`SL(2, ℝ)` of the holonomy of the metric along `γ`.  Then the value of `Tr` on the class of `K`,
evaluated at the positive square roots of the shear coordinates, is the trace of `M`.  A
hyperbolic metric, complete or not, is given there by a developing map on a covering space of
`S` that sends the lifted faces of `lam` onto ideal triangles.

Catalogue: qt-thm-newst-113

First proved or stated (we believe): Bonahon, Wong (2011), Quantum traces for representations of surface groups in SL2(C).
See more: bonahon-wong-quantum-traces p.2
See more: bonahon-wong-quantum-traces p.8

Convention: the quantum trace map is a member of a quantum trace family: one exists, the claim is for every one; the punctured surface need not be connected; hyperbolic metrics, given by developing maps, shear coordinates and the lift of the holonomy are those of `Teichmuller.IsClassicalTrace`.
-/
theorem exists_isQuantumTrace_shearEval_eq_trace :
    (∃ Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
        (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
        lam.IsSmooth (𝓡∂ 2) o →
          ((CoarseStatedSkein o ℂ ((1 : ℂˣ)⁻¹ ^ 2))ᵐᵒᵖ →ₐ[ℂ]
            ↥(ChekhovFock.balanced (1 : ℂˣ) lam.side)),
      IsQuantumTrace (1 : ℂˣ) Tr) ∧
    ∀ Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
        (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
        lam.IsSmooth (𝓡∂ 2) o →
          ((CoarseStatedSkein o ℂ ((1 : ℂˣ)⁻¹ ^ 2))ᵐᵒᵖ →ₐ[ℂ]
            ↥(ChekhovFock.balanced (1 : ℂˣ) lam.side)),
      IsQuantumTrace (1 : ℂˣ) Tr →
      ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [IsManifold (𝓡∂ 2) ∞ S] [BoundarylessManifold (𝓡∂ 2) S]
        (o : Manifold.Orientation (𝓡∂ 2) S) (F : Type v) (E : Type t) [Fintype F] [Fintype E]
        (lam : Surface.IdealTriangulation S F E) (h : lam.IsSmooth (𝓡∂ 2) o),
        Surface.IsPuncturedBordered o →
          Teichmuller.IsClassicalTrace o lam (Tr S o F E lam h) := sorry

end Skein
