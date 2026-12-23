/-
The quantum trace of Bonahon and Wong: classical limit.
-/
import Canon.Lemmas.QuantumTrace.BaseChange.Laurent
import Canon.Lemmas.QuantumTrace.Classical.ClassicalLimit
import Canon.Lemmas.QuantumTrace.Injective
import Canon.Lemmas.QuantumTrace.TraceExists
import Canon.QuantumTrace.Trace.Statements

/-!
# The quantum trace of Bonahon and Wong: classical limit

`Skein.exists_isQuantumTrace_shearEval_eq_trace_proved`: at the parameter `1` a quantum trace is
the classical trace.
-/

open scoped Manifold ContDiff
open MulOpposite

universe u v t

namespace Skein

/-- **Classical limit of the quantum trace** (Bonahon–Wong, *Quantum traces*, Theorem 1 and
§1): there is a quantum trace family for the parameter `1`, and every quantum trace family for
the parameter `1` assigns to an oriented punctured surface without boundary with an ideal
triangulation a classical trace in the sense of `Teichmuller.IsClassicalTrace`: for a knot `K`
with vertical framing over an immersed closed curve `γ` and a hyperbolic metric with shear
coordinates `x`, the value on the class of `K`, evaluated at the positive square roots of the
numbers `x e`, is the trace of the canonical lift to `SL(2, ℝ)` of the holonomy of the metric
along `γ`.

Route: the source obtains its Theorem 1 from Theorem 11 by restriction to the surfaces without
boundary (§3.4) and gives no separate argument for the clause at `ω = 1`.  Its §1 prepares the
comparison.  Lemma 3 (§1.3) computes the lift of the holonomy along a curve transverse to the
edges, up to conjugation, as the product over the edges crossed of the diagonal matrices
`S(X)` and of matrices `M_j`, one for each piece of the curve in a face, with signs `ε_j` given
by the turning of the tangent along the piece; its proof is left as an exercise.  Lemma 4
(§1.4) expands the trace of this product as a sum over the states at the crossings.  That this
sum is the value of the quantum trace at `ω = 1`, by the State Sum Property and the Elementary
Cases, is left to the reader.  Here Theorem 11 is `Skein.IsQuantumTrace.exists_isQuantumTrace`,
and a quantum trace family assigns to the surface its face trace
(`Skein.IsQuantumTrace.isFaceTrace`), whose value on a tangle is the sum over the states of the
values of the pieces in the faces.  Lemma 3 is
`Teichmuller.IsShearCoordinates.trace_eq_itineraryTrace_of_secantLift`, on the core
`Teichmuller.trace_eq_trace_prod_of_pieces`, with the matrices `Teichmuller.shearMatrix` and
`Teichmuller.turnMatrix` and the trace `Teichmuller.itineraryTrace` of their product.  Lemma 4
is `Matrix.trace_list_prod_ofFn`, in the form `Teichmuller.coe_itineraryTrace_eq_sum`.  The
comparison is `Skein.IsFaceTrace.shearEval_mk_eq_itineraryTrace`, with
`Skein.triangleTrace_mk_of_isVerticalArc_one` for the value of one piece, and the assembly is
`Skein.IsQuantumTrace.isClassicalTrace`.

Departure: Lemma 3 is not proved for an arbitrary immersed curve transverse to the edges, and
no sign `ε_j` occurs.  The curve `γ` is first moved by a diffeomorphism of the surface isotopic
to the identity into a position in which it crosses the edges transversally, two consecutive
pieces form a simple arc, and two pieces which meet have their heights wholly separated
(`Surface.IdealTriangulation.exists_diffeomorph_isCutStructure_short`, for the band of the knot
given by `Skein.StatedTangle.IsVerticalKnot.exists_pos_isTangleParam`); then every piece is
simple, all `ε_j` are `1`, and the skein relation is not applied at the double points of the
curve.  The class of the knot does not change
(`Skein.CoarseStatedSkein.exists_isVerticalKnot_comp_eq`), and its heights are changed, without
changing the class, so that the band crosses the edges at different heights
(`Surface.IdealTriangulation.IsCutStructure.exists_heights_isotopicB`).  The pieces of the band
in a face are separated by their heights wherever they meet, and the class of their union is
the product of their classes (`Skein.StatedSkein.map_mk_verticalBand_eq_prod_of_isSeparatedArcs`)
after exchanges of heights on the sides, which cost nothing at the parameter `1`
(`Skein.StatedSkein.mk_verticalBand_exchange_of_isSeparatedArcs`).  The curves of the isotopy
are only continuous, so the canonical lift of the holonomy is characterised by secant
directions instead of tangents (`Teichmuller.IsFrameLiftOn`, `Teichmuller.secantDir`,
`Teichmuller.exists_pos_isTangentLift_iff_isFrameLiftOn_secantDir`) and followed along the
isotopy (`Teichmuller.IsHolonomyLift.exists_secantLift_of_isotopicB`).
The matrix of a piece which returns to the side it left is a quarter turn whose sign is read
from the order of its two ends along the side, not from the turning of a tangent.  A
hyperbolic metric is any developing map with shear coordinates, complete or not, on a component of
the surface, which need not be connected, and the hypothesis `Surface.IsPuncturedBordered` is not
used. -/
theorem exists_isQuantumTrace_shearEval_eq_trace_proved :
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
          Teichmuller.IsClassicalTrace o lam (Tr S o F E lam h) :=
  ⟨IsQuantumTrace.exists_isQuantumTrace.{u, v, t} (1 : ℂˣ),
    fun _ hTr S _ _ _ _ o F E _ _ lam h _ => hTr.isClassicalTrace S o F E lam h⟩

end Skein
