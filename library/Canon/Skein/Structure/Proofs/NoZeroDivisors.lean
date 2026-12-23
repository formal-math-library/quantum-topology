/-
Proof that the skein algebra of a surface of finite type at `exp (π i / N)` has no zero divisors.
-/
import Canon.Skein.Structure.Statements
import Canon.Lemmas.Skein.ClosedDomain.ClosedModel
import Canon.Lemmas.Skein.Domain.Assembly

/-!
# The skein algebra of a surface of finite type has no zero divisors: proof

The statement is the case `ζ = exp (π i / N)` of
`Skein.SkeinAlgebra.isDomain_of_isOfType_of_closed`, which holds at every nonzero complex
parameter, fed with the closed surfaces of genus at least two,
`Skein.SkeinAlgebra.exists_noZeroDivisors_complex_of_two_le`.  Its proof compares leading terms:
for a punctured surface of negative Euler characteristic those of the quantum trace of an ideal
triangulation, for a closed surface of genus at least two those of the curves in normal position
on a triangulation along a pants decomposition.  The sphere, the plane, the annulus and the
torus, which have no ideal triangulation, are computed.
-/

open scoped Manifold ContDiff

namespace Skein

attribute [local instance 2000] ContMDiffAdd.toIsManifold

/-- Route: the published proof is one sentence: the lead term of a product of two skeins does
not cancel, by the theorem on lead terms of products (Theorem 2.6 of the source, quoted from
Abdiel and Frohman), where the simple diagrams are ordered by their numbers of points on the
edges of an ideal triangulation.  The statement here is the case `ζ = exp (π i / N)` of
`Skein.SkeinAlgebra.isDomain_of_isOfType_of_closed`, from
`Skein.SkeinAlgebra.noZeroDivisors_of_isOfType_of_closed`, and the lemmas that stand for the
cited theorem are the following.

For a surface with an ideal triangulation, that is with punctures and of negative Euler
characteristic (`Surface.IsOfType.exists_idealTriangulation_isSmooth`), the lead terms are
those of the quantum trace of Bonahon and Wong: the classes of the multicurves, a basis, have
pairwise different leading monomials in a quantum torus, given by the numbers of points of a
multicurve in normal position on the edges (`Skein.exists_linearMap_basis_hasLeading`), the
trace reverses products, and a quantum torus over a domain has no zero divisors
(`Skein.SkeinAlgebra.noZeroDivisors_of_isOfType_punctured`).

Departures: the source's theorem on lead terms needs an ideal triangulation, while a surface of
finite type may be closed or of non-negative Euler characteristic.  The skein algebras of the
sphere and of the plane are the ring of coefficients, that of the annulus is a polynomial ring,
and that of the torus lies in a quantum torus by the theorem of Frohman and Gelca
(`Skein.SkeinAlgebra.noZeroDivisors_of_isOfType_sphere`,
`Skein.SkeinAlgebra.noZeroDivisors_of_isOfType_plane`,
`Skein.SkeinAlgebra.noZeroDivisors_of_isOfType_annulus`,
`Skein.SkeinAlgebra.noZeroDivisors_of_isOfType_torus`).  A closed surface of genus at least two
(`Skein.SkeinAlgebra.exists_noZeroDivisors_complex_of_two_le`) is cut into pairs of pants, each
pair of pants into five triangles with their vertices on the pants curves, one vertex on every
curve (`Surface.PantsPattern.exists_pantsModel`).  The curves in normal position on the
complement of the vertices have edge numbers, and in the skein algebra of the closed surface
the product of two of them is an invertible multiple of a curve with the sum of the edge
numbers, up to curves with smaller edge numbers
(`Skein.exists_curveClass_image_val_mul_sub_smul_mem_span`, again from the quantum trace).
Different curves in normal position may be isotopic in the closed surface, so the lead term is
taken among the curves which leave every pants curve on one side of its vertex only, with
positive numbers on the pants curves and the triangle inequalities in every pair of pants:
these are multicurves of the closed surface
(`Surface.IdealTriangulation.IsNormalCurve.isSmoothMulticurve_image_val_of_triangularCone`),
they have the least edge numbers in their isotopy class
(`Surface.IdealTriangulation.IsNormalCurve.apply_inl_le_and_sum_le_of_triangularCone`), and
their class is given by their numbers on the pants curves and their twists
(`Surface.IdealTriangulation.IsNormalCurve.coneKey_eq_of_triangularCone`,
`Skein.curveClass_image_val_eq_of_coneKey`).  Finitely many multicurves are carried to curves
of this kind by Dehn twists along curves parallel to the pants curves
(`Skein.SkeinAlgebra.exists_algEquiv_forall_mem_coneVectors`, from
`Skein.exists_curveClass_image_eq_of_twist`), and the criterion which puts this together is
`Skein.SkeinAlgebra.nonempty_leadingLift_of_pantsPattern`, followed by
`Skein.GradedDomain.noZeroDivisors_of_leading_lift`.  Two oriented surfaces of one type are
diffeomorphic (`Surface.exists_diffeomorph_of_isOfType_punctured`).  The number `N` need not be
odd: the proof holds at every nonzero complex parameter. -/
theorem SkeinAlgebra.noZeroDivisors_of_odd_proved {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
    [IsManifold I ∞ F] [T2Space F] (o : Manifold.Orientation I F) {g p : ℕ}
    (hF : Surface.IsOfType F g 0 p)
    {N : ℕ} (_hN : Odd N) :
    NoZeroDivisors (SkeinModule (thickenedOrientation o) ℂ
      (Units.mk0 (Complex.exp (Real.pi * Complex.I / N)) (Complex.exp_ne_zero _))) :=
  (SkeinAlgebra.isDomain_of_isOfType_of_closed _
    (SkeinAlgebra.exists_noZeroDivisors_complex_of_two_le _) o hF).to_noZeroDivisors

end Skein
