/-
The quantum trace of Bonahon and Wong: injectivity.
-/
import Canon.Lemmas.QuantumTrace.BaseChange.Laurent
import Canon.Lemmas.QuantumTrace.Classical.ClassicalLimit
import Canon.Lemmas.QuantumTrace.Injective
import Canon.Lemmas.QuantumTrace.TraceExists
import Canon.QuantumTrace.Trace.Statements

/-!
# The quantum trace of Bonahon and Wong: injectivity

`Skein.exists_isQuantumTrace_injective_proved`: a quantum trace is injective on the skein
algebra of stated tangles of a surface without boundary.
-/

open scoped Manifold ContDiff
open MulOpposite

universe u v t

namespace Skein

/-- **Injectivity of the quantum trace** (Bonahon–Wong, *Quantum traces*, Proposition 29): for a
nonzero complex number `w` and `A = w⁻²` there is a quantum trace family, and in every quantum
trace family the homomorphisms of the punctured surfaces without boundary are injective.

Route: the published proof (Bonahon–Wong, *Quantum traces*, §8) has three steps and cites no
other result.  (1) The skein algebra is spanned by the simple skeins, the classes of the
multicurves with vertical framing no component of which is homotopic to `0`: here Przytycki's
basis `Skein.exists_basis_curveClass_smoothMulticurveClass`.  (2) By the state sum the highest
term of the quantum trace of a simple skein `[K]` is a nonzero multiple of the monomial whose
exponents are the intersection numbers of `K` with the edges: here
`Skein.IsFaceTrace.repr_apply_mk_of_isNormalCurve`, for a multicurve in normal position
(`Surface.IdealTriangulation.IsNormalCurve`) and the numbers of its points on the edges; every
isotopy class has such a member (`Surface.IdealTriangulation.IsNormalCurve.exists_mem`).
(3) A simple skein is recovered from these numbers: here
`Surface.IdealTriangulation.IsNormalCurve.mk_eq_mk`.  The conclusion, looking at a term with
maximal exponents, is `LinearMap.injective_of_leading`, and the statement is
`Skein.IsFaceTrace.injective`, for the face trace which a quantum trace assigns to the surface
(`Skein.IsQuantumTrace.isFaceTrace`); the existence of a quantum trace family is
`Skein.IsQuantumTrace.exists_isQuantumTrace`.

Departure: the quantum trace of this library is defined on the skein algebra of stated tangles,
whose skein relation is drawn with upright ribbons, while the multicurve basis belongs to the
Kauffman bracket skein algebra of framed links, whose relation is drawn with flat bands.  The
two are compared by the bridge map `Skein.exists_algHom_skeinModule_coarseStatedSkein`, a
surjective algebra map which sends a framed link to the stated tangle with the same points; it
exists because a flat skein triple satisfies the relation of the ribbons
(`Skein.IsSkeinTriple.tangleSkein_mk_ofLink`: the bands are turned by quarter turns near the
ends of the ball, and the half twists so created on a smoothing are removed by one homotopy of
the framing along the whole component, `Skein.KRel.thinIsotopic_of_sideDet_lift`).  The
injectivity is proved for the composite of the quantum trace with the bridge map
(`Skein.IsFaceTrace.injective_comp_bridge`) and descends because the bridge map is
surjective; no injectivity of the bridge map is used.  In (2) and (3) the multicurves are not
moved by isotopies of the surface: a member in normal position is reached by free homotopies of
the components (transversality to the edges, then removal of the pieces which return to the
side of a face they left), and two multicurves in normal position with the same numbers are
freely homotopic component by component; such multicurves are isotopic because at `A = -1` the
class of a framed link in the skein module depends only on the free homotopy classes of its
components (`Skein.Homotopy.mk_eq_of_hasCores_of_homotopic`) and the classes of the multicurves
are linearly independent there (`Surface.IsCurveSystem.smoothIsotopic_of_homotopic`).  The
numbers of points on the edges of a member in normal position stand for the geometric
intersection numbers of the source; that they are minimal in the isotopy class is not used.  In
(2) the pieces of the vertical band in a face are arcs with all states `+` whose heights on the
three sides need not come from one order of the arcs; two ends of equal state on one side are
exchanged at the cost of a unit (`Skein.StatedSkein.mk_verticalBand_exchange`), after which the
piece is a product of corner arcs (`Skein.IsPlusArcFamily.exists_unit_smul_monomial`), and the
comparison of exponents is `Skein.IsFaceTrace.isUnit_repr_and_le_of_plus`. -/
theorem exists_isQuantumTrace_injective_proved (w : ℂˣ) :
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
        Surface.IsPuncturedBordered o → Function.Injective (Tr S o F E lam h) :=
  ⟨IsQuantumTrace.exists_isQuantumTrace.{u, v, t} w, fun _ hTr _ _ _ _ _ _ _ _ _ _ h _ =>
    (hTr.isFaceTrace h).injective h⟩

end Skein
