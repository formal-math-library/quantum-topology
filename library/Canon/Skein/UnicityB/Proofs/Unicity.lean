/-
Proof of the unicity theorem for the Kauffman bracket skein algebra of a surface of finite type
at a root of unity.
-/
import Canon.Skein.UnicityB.Statements
import Canon.Lemmas.Skein.ClosedDomain.ClosedModel
import Canon.Lemmas.Skein.Domain.Assembly

/-!
# The unicity theorem for skein algebras: proof

The skein algebra of a surface of finite type at a complex root of unity is affine almost Azumaya
(`Skein.SkeinAlgebra.isAffineAlmostAzumaya_of_isOfType_of_closed`, with the closed surfaces of
genus at least two from `Skein.SkeinAlgebra.exists_noZeroDivisors_complex_of_two_le`), and the
unicity theorem for affine almost Azumaya algebras, `Unicity.exists_classicalShadow_unicity`,
applies to it.
-/

open scoped Manifold ContDiff

namespace Skein

attribute [local instance 2000] ContMDiffAdd.toIsManifold

/-- Route: the published proof applies the unicity theorem for prime affine algebras which are
finite over their centres (Theorem 2.7 of the source) to the skein algebra, which has no zero
divisors and so is prime (its Theorem 3.10), is affine by Bullock's theorem (its [17]) and is
spanned over its centre by `r` elements (its Theorem 5.1).  The three properties of the skein
algebra are put together in `Skein.SkeinAlgebra.isAffineAlmostAzumaya_of_isOfType_of_closed`,
and the lemmas that stand for the four cited results are the following.

Theorem 2.7 is `Unicity.exists_classicalShadow_unicity`, the reading on the maximal spectrum of
the centre `Z` of `Unicity.exists_irrep_unicity`, the characters of `Z` being the points of its
maximal spectrum (`Unicity.surjective_kerMaximal`, `Unicity.injective_kerMaximal`).  There `Z`
is a domain (`Unicity.center_isDomain_of_prime`) and the algebra tensored with the fraction
field of `Z` is prime with centre that field (`Unicity.fracTensor_prime`,
`Unicity.fracTensor_isCentral`); a nonzero `c` of `Z` exists such that the fibre of the algebra
at a character `τ` of `Z` with `τ c ≠ 0` is a simple ring of dimension `N²`, the rank over `Z`
(`Unicity.exists_generic_fibres`), so that the simple modules with such a central character are
isomorphic of dimension `N` (`Unicity.nonempty_linearEquiv_of_simple_fibre`,
`Unicity.finrank_eq_of_simple_fibre`); the set `c ≠ 0` is open and dense
(`Unicity.dense_setOf_notMem_asIdeal`); every character of `Z` is a central character
(`Unicity.exists_isSimpleModule_character`); no irreducible representation has dimension more
than `N` (`Unicity.finrank_sq_le_of_span_eq_top`); and at most `r` classes of irreducible
representations share a central character when `r` elements span the algebra over `Z`
(`MatrixRep.Irrep.encard_centralCharacter_preimage_le`).
Departure: the source takes these facts from the theory of rings with polynomial identities
(Posner, Artin and Procesi, the Azumaya locus); here the bound on the dimensions comes from
Burnside's theorem and a Capelli sum, and the generic fibres from a basis of the algebra over
the fraction field of `Z` made of its own elements.

Theorem 3.10 is `Skein.SkeinAlgebra.isDomain_of_isOfType_of_closed`, from
`Skein.SkeinAlgebra.noZeroDivisors_of_isOfType_of_closed`.  As in the source, a punctured
surface of negative Euler characteristic is embedded in a quantum torus by the quantum trace of
an ideal triangulation (`Skein.SkeinAlgebra.noZeroDivisors_of_isOfType_punctured`).  For the
other surfaces the source refers to Przytycki and Sikora (its [36]); here the sphere, the plane,
the annulus and the torus are computed (`Skein.SkeinAlgebra.noZeroDivisors_of_isOfType_sphere`,
`Skein.SkeinAlgebra.noZeroDivisors_of_isOfType_plane`,
`Skein.SkeinAlgebra.noZeroDivisors_of_isOfType_annulus`,
`Skein.SkeinAlgebra.noZeroDivisors_of_isOfType_torus`), and a closed surface of genus at least
two is triangulated along a pants decomposition, with one vertex on every pants curve
(`Skein.SkeinAlgebra.exists_noZeroDivisors_complex_of_two_le`, on the surface
`Surface.PantsPattern.exists_pantsModel`): the curves in normal position on the complement of
the vertices have leading terms in the quantum torus of the triangulation
(`Skein.exists_curveClass_image_val_mul_sub_smul_mem_span`), those which leave every pants
curve on one side of its vertex only are classified in the closed surface by their numbers on
the pants curves and their twists
(`Surface.IdealTriangulation.IsNormalCurve.apply_inl_le_and_sum_le_of_triangularCone`,
`Surface.IdealTriangulation.IsNormalCurve.coneKey_eq_of_triangularCone`,
`Skein.curveClass_image_val_eq_of_coneKey`), finitely many multicurves are brought into this
position by Dehn twists (`Skein.SkeinAlgebra.exists_algEquiv_forall_mem_coneVectors`), and the
criterion is `Skein.SkeinAlgebra.nonempty_leadingLift_of_pantsPattern`.
Departure: the cited proof for closed surfaces filters the skein algebra by the Dehn–Thurston
coordinates of a pants decomposition; here the leading terms are those of the quantum trace on
the complement of finitely many points.

Bullock's theorem is `Skein.SkeinAlgebra.finiteType_of_isOfType`, by Bullock's induction on the
number of times that a link runs through the handles of the surface, with the edges of a cut
system of the surface in the place of the handles.

Theorem 5.1 is `Skein.SkeinAlgebra.finite_center_of_isOfType`.  Three points are removed from
the surface, which then has a smooth ideal triangulation; its skein algebra is finite over its
centre by the leading terms of the quantum trace and the central elements `T_N(γ)²` of the
simple closed curves `γ`, `N` the order of `A⁴`
(`Skein.SkeinAlgebra.isPrimeRing_and_finite_center_and_dim_eq_piDegree`,
`Skein.KCF.aeval_chebyshev_sq_curveClass_mem_center`); and the skein algebra of the surface is
a quotient of it (`Skein.SkeinAlgebra.inclOpens_surjective_of_finite_compl`,
`Module.Finite.center_of_surjective`).
Departure: the source spans the skein algebra over its centre by the `(2m)^s` products
`T_{k₁}(J₁) ⋯ T_{k_s}(J_s)` with `k_i < 2m` of a theorem of Abdiel and Frohman, and this number
is its `r`; here `r` is the number of elements of a finite set that spans the algebra over its
centre, found from the leading terms on the triangulated surface. -/
theorem SkeinAlgebra.unicity_proved {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
    (o : Manifold.Orientation I F) {g p : ℕ} (hF : Surface.IsOfType F g 0 p) (ζ : ℂˣ)
    (hζ : IsOfFinOrder ζ) :
    ∃ (U : Set (MaximalSpectrum
        (Subalgebra.center ℂ (SkeinModule (thickenedOrientation o) ℂ ζ)))) (r N : ℕ),
      IsOpen U ∧ Dense U ∧
      (∀ y ∈ U, ∃! ρ : MatrixRep.Irrep ℂ (SkeinModule (thickenedOrientation o) ℂ ζ),
        ρ.classicalShadow = y) ∧
      (∀ ρ : MatrixRep.Irrep ℂ (SkeinModule (thickenedOrientation o) ℂ ζ),
        ρ.classicalShadow ∈ U → ρ.dim = N) ∧
      Ring.rankOverCenterB (SkeinModule (thickenedOrientation o) ℂ ζ) = ((N ^ 2 : ℕ) : Cardinal) ∧
      ∀ y ∉ U, (MatrixRep.Irrep.classicalShadow ⁻¹' {y}).encard ≤ r ∧
        ∀ ρ : MatrixRep.Irrep ℂ (SkeinModule (thickenedOrientation o) ℂ ζ),
          ρ.classicalShadow = y → ρ.dim ≤ N :=
  Unicity.exists_classicalShadow_unicity ℂ _
    (SkeinAlgebra.isAffineAlmostAzumaya_of_isOfType_of_closed ζ hζ
      (SkeinAlgebra.exists_noZeroDivisors_complex_of_two_le ζ) o hF)

end Skein
