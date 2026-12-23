/-
Proof that the complex skein algebra of a surface of finite type at a root of unity is a domain
and is finitely generated as a module over its centre.
-/
import Canon.Skein.UnicityB.Statements
import Canon.Lemmas.Skein.ClosedDomain.ClosedModel
import Canon.Lemmas.Skein.Domain.Assembly

/-!
# The skein algebra at a root of unity is a domain, finite over its centre: proof

The absence of zero divisors is `Skein.SkeinAlgebra.isDomain_of_isOfType_of_closed`, which holds
at every nonzero complex parameter, fed with the closed surfaces of genus at least two,
`Skein.SkeinAlgebra.exists_noZeroDivisors_complex_of_two_le`.  It is proved type by type.  A
punctured surface of negative Euler characteristic has an ideal triangulation, and the quantum
trace embeds its skein algebra in a quantum torus.  The sphere, the plane, the annulus and the
torus are computed.  A closed surface of genus at least two is cut into pairs of pants, each pair
of pants into five triangles with their vertices on the pants curves; the curves in normal
position on the complement of the vertices have leading terms in the quantum torus of this
triangulation, and those which leave every pants curve on one side of its vertex only are
classified in the closed surface by their numbers on the pants curves and their twists.

Finiteness over the centre is `Skein.SkeinAlgebra.finite_center_of_isOfType`: it is proved on
the surface without three further points, which has an ideal triangulation in every case, and
passes to the quotient.
-/

open scoped Manifold ContDiff

namespace Skein

attribute [local instance 2000] ContMDiffAdd.toIsManifold

/-- Route: the source states the theorem without proof, part (a) with a reference to Przytycki
and Sikora, *Skein algebras of surfaces* (its [25]), and part (b) with a reference to the paper
*Unicity for representations of the Kauffman bracket skein algebra* of the same three authors
(its [9]).  The lemmas that stand for the two cited results:

Part (a) is `Skein.SkeinAlgebra.isDomain_of_isOfType_of_closed`, applied to
`Skein.SkeinAlgebra.exists_noZeroDivisors_complex_of_two_le`.  The algebra is not the zero ring,
the classes of the multicurves being a basis (`Skein.SkeinAlgebra.nontrivial_of_isOfType`), and
it has no zero divisors by `Skein.SkeinAlgebra.noZeroDivisors_of_isOfType_of_closed`, over every
domain at `A = w⁻²`.  Two oriented surfaces of one type are diffeomorphic
(`Surface.exists_diffeomorph_of_isOfType_punctured`), and the types are treated one by one.
A surface with punctures and negative Euler characteristic has a smooth ideal triangulation
(`Surface.IsOfType.exists_idealTriangulation_isSmooth`), whose quantum trace embeds the skein
algebra, reversing products, in a quantum torus
(`Skein.SkeinAlgebra.noZeroDivisors_of_isOfType_punctured`, from
`Skein.exists_linearMap_basis_hasLeading`).  The skein algebras of the sphere and of the plane
are the ring of coefficients and that of the annulus is a polynomial ring
(`Skein.SkeinAlgebra.noZeroDivisors_of_isOfType_sphere`,
`Skein.SkeinAlgebra.noZeroDivisors_of_isOfType_plane`,
`Skein.SkeinAlgebra.noZeroDivisors_of_isOfType_annulus`); that of the torus lies in a quantum
torus by the theorem of Frohman and Gelca
(`Skein.SkeinAlgebra.noZeroDivisors_of_isOfType_torus`).

A closed surface of genus at least two is `Skein.SkeinAlgebra.exists_noZeroDivisors_of_two_le`.
The surface is that of a pants pattern (`Surface.PantsPattern.exists_pantsModel`): pairs of pants
glued along curves, each pair of pants made of five triangles whose vertices lie on the curves,
one vertex on every curve.  On the complement of the vertices the triangles are a smooth ideal
triangulation, and a curve in normal position has its numbers of points on the edges.  In the
skein algebra of the closed surface the product of two such curves is an invertible multiple of
a curve in normal position with the sum of the edge numbers, up to curves with smaller edge
numbers (`Skein.exists_curveClass_image_val_mul_sub_smul_mem_span`, from the quantum trace of
the complement of the vertices).  The criterion
`Skein.GradedDomain.noZeroDivisors_of_leading_lift` for such a family, read on the pattern in
`Skein.SkeinAlgebra.nonempty_leadingLift_of_pantsPattern`, has five hypotheses on the cone of the
pattern, the edge numbers of the curves which in both pairs of pants at a pants curve leave it
on one side of its vertex only, and on the triangular cone, where moreover the numbers on the
pants curves are positive and satisfy the triangle inequalities in every pair of pants.

* A curve of the triangular cone is a multicurve of the closed surface
  (`Surface.IdealTriangulation.IsNormalCurve.isSmoothMulticurve_image_val_of_triangularCone`).
* Among the curves in normal position which are isotopic to it in the closed surface, it has
  the least numbers on the pants curves and, these being equal, the least total edge number
  (`Surface.IdealTriangulation.IsNormalCurve.apply_inl_le_and_sum_le_of_triangularCone`).  For
  the pants curves this is
  `Surface.IdealTriangulation.IsNormalCurve.apply_inl_le_of_smoothIsotopic_of_mixedCone`: the
  word of the pants curves which a closed curve crosses, read in a free group, is cyclically
  reduced for a curve of the triangular cone, and the words of freely homotopic curves are
  conjugate (`Surface.IsWallItinerary.ncard_le_encard_of_loopHomotopic`).
* Two isotopic curves of the triangular cone have the same numbers on the pants curves and the
  same twists (`Surface.IdealTriangulation.IsNormalCurve.coneKey_eq_of_triangularCone`, from
  `Surface.IdealTriangulation.IsNormalSystem.twist_eq_of_equiv_loopHomotopic`).
* Two curves of the cone with the same numbers on the pants curves and the same twists have
  the same class in the skein algebra (`Skein.curveClass_image_val_eq_of_coneKey`): a strand
  slides across a vertex without changing the class (`Skein.curveClass_image_val_eq_of_slide`).
* Every finite set of isotopy classes of multicurves is carried into the cone by one
  diffeomorphism of the surface (`Skein.exists_diffeo_forall_mem_coneVectors`, which gives the
  automorphism `Skein.SkeinAlgebra.exists_algEquiv_forall_mem_coneVectors` of the skein
  algebra).  A multicurve is isotopic to a curve in normal position with the least total
  number of points on the pants curves.  For such a curve one of the five corners of a pair of
  pants at each of its ports is empty
  (`Surface.IdealTriangulation.IsNormalCurve.exists_portCorner_eq_zero_of_forall_le`; otherwise
  a run of corners slides across the vertex or the innermost strand is pulled across it,
  `Surface.IdealTriangulation.IsNormalCurve.exists_forall_sameCycle_lt`), and slides make the
  curve leave the pants curves on one side of the vertices in the pairs of pants of one colour
  (`Surface.IsSmoothClosedTriangulation.exists_isNormalCurve_forall_hole_eq_zero`).  The Dehn
  twist along a curve parallel to a pants curve then adds to the edge numbers those of the
  parallel curve, as many times as the curve has points on the pants curve
  (`Skein.exists_curveClass_image_eq_of_twist`), and enough twists bring the curve into the
  cone (`Surface.IsSmoothClosedTriangulation.exists_forall_exists_isNormalCurve_mem_coneVectors`).

Departures in part (a): the cited proof filters the skein algebra by the Dehn–Thurston
coordinates of a pants decomposition.  Here the leading terms are those of the quantum trace on
the complement of finitely many points, as for the punctured surfaces, and the pants
decomposition enters through the cone; instead of coordinates for all multicurves, finitely
many multicurves at a time are twisted into the cone.  The surfaces of non-negative Euler
characteristic are computed one by one.

Part (b) is `Skein.SkeinAlgebra.finite_center_of_isOfType`.  Three points are removed from the
surface; what is left has a smooth ideal triangulation whatever the genus and the number of
punctures are, so its skein algebra is finite over its centre by
`Skein.SkeinAlgebra.isPrimeRing_and_finite_center_and_dim_eq_piDegree`: finitely many simple
closed curves in normal position generate the edge numbers of all multicurves, the square of
the Chebyshev polynomial `T_N` of a simple closed curve is central for `N` the order of `A⁴`
(`Skein.KCF.aeval_chebyshev_sq_curveClass_mem_center`), and an induction on leading terms in
the quantum torus gives the finiteness (`Skein.QuantumTorus.finite_of_hasLeading`).  The skein
algebra of the surface is a quotient of that of the surface without the three points
(`Skein.SkeinAlgebra.inclOpens_surjective_of_finite_compl`), and a quotient of an algebra which
is finite over its centre is finite over its centre (`Module.Finite.center_of_surjective`).
Departure in part (b): the cited proof spans the skein algebra by products of Chebyshev
polynomials of finitely many curves, a theorem of Abdiel and Frohman, and reduces the exponents
by the central elements `T_{2mq}` of these curves; here the spanning set comes from the leading
terms of the multicurves on a triangulated surface, with central elements of the same kind, and
the three further punctures make a triangulation available for every surface of finite type. -/
theorem SkeinAlgebra.isDomain_and_finite_center_proved {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
    [IsManifold I ∞ F] [T2Space F] (o : Manifold.Orientation I F) {g p : ℕ}
    (hF : Surface.IsOfType F g 0 p)
    (ζ : ℂˣ) (hζ : IsOfFinOrder ζ) :
    IsDomain (SkeinModule (thickenedOrientation o) ℂ ζ) ∧
      Module.Finite (Subalgebra.center ℂ (SkeinModule (thickenedOrientation o) ℂ ζ))
        (SkeinModule (thickenedOrientation o) ℂ ζ) :=
  ⟨SkeinAlgebra.isDomain_of_isOfType_of_closed ζ
      (SkeinAlgebra.exists_noZeroDivisors_complex_of_two_le ζ) o hF,
    SkeinAlgebra.finite_center_of_isOfType o hF ζ hζ⟩

end Skein
