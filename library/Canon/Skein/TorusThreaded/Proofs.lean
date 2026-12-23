/-
The proofs of the product-to-sum formula of Frohman and Gelca and of their theorem on the skein
algebra of the torus.
-/
import Canon.Skein.TorusThreaded.Statements
import Canon.Lemmas.Skein.TorusThreaded
import Canon.Lemmas.Skein.TorusDoubleCrossing
import Canon.Lemmas.Skein.TorusThreadedBasis
import Canon.Lemmas.Skein.TorusCurveSpan
import Canon.Lemmas.Skein.Shadow.Span

/-!
# The skein algebra of the torus: proofs

The formula `(p, q)_T * (r, s)_T = A ^ (p s - q r) (p + r, q + s)_T +
A ^ (-(p s - q r)) (p - r, q - s)_T` is proved for all integers, over every commutative ring and
at every unit `A`.  The two geometric inputs are the product of two curves crossing once and
the product of two curves crossing twice; the rest is an induction on the determinant
`p s - q r`.

The isomorphism of the skein algebra of the torus with the symmetric part of the quantum torus
follows from the formula once the unit and the threaded elements are known to form a basis of
the skein algebra: they span it, by diagrams of links in the thickened torus and by families of
curves in its covering by `ℝ³`, and they are linearly independent, because the symmetric part
of the quantum torus is a simple ring at a generic parameter.
-/

namespace Skein

/-- The product-to-sum formula of Frohman and Gelca: in the skein algebra of the torus, for all
integers `p`, `q`, `r`, `s`,
`(p, q)_T * (r, s)_T = A ^ (p s - q r) (p + r, q + s)_T + A ^ (-(p s - q r)) (p - r, q - s)_T`.

Route: Frohman and Gelca, Theorem 1: induction on the intersection number of the two threaded
curves, taken here as its value `|p s - q r|` from their Remark 1 (the geometric intersection
number itself is not formalised).  The induction is run for an abstract family of classes in
`Skein.TorusProductToSum.pts_all` and `Skein.TorusProductToSum.product_to_sum`, and applied to
the curves of the torus in `Skein.torusThreaded_mul_torusThreaded_of_basis`.  Parallel curves,
of intersection number `0`, are `Skein.TorusProductToSum.pts_of_det_eq_zero`, from
`Polynomial.Chebyshev.C_mul_C`.  In Case 1, their Lemma 1 with its linear Diophantine equation
is `Skein.TorusProductToSum.exists_decomposition`, and the computation which follows it is
`Skein.TorusProductToSum.primitive_step`; both enter
`Skein.TorusProductToSum.pts_primitive_pos`.  Case 2, a threaded factor, is
`Skein.TorusProductToSum.pts_smul_left` and `Skein.TorusProductToSum.pts_smul_right`, from the
recursion `Polynomial.Chebyshev.C_eq` of the Chebyshev polynomials.  The skein relation is
`Skein.SkeinModule.mk_skeinTriple` and the value of a trivial loop is
`Skein.SkeinModule.mk_trivialUnion`.
Departures.  (1) No homeomorphism of the torus is used to bring the second curve to `(0, 1)`:
the induction treats all pairs of slopes at once, and the base cases are proved for every
integer basis of determinant `1`, in the linear coordinates of that basis, through coverings of
the thickened torus by `ℝ³` (`Skein.isLatticeCover_frameCover_int`,
`Skein.isLatticeCover_frameCover_half`).  Negative determinants are reduced to positive ones by
`Skein.TorusProductToSum.pts_of_neg_right`, from the symmetry `Skein.torusCurve_neg_neg`.
(2) The two base cases which the source settles by inspection are proved from the skein
relation.  Intersection number one, the source's case `p = 1`, is
`Skein.curveClass_torusCurve_mul_of_det_eq_one`: the crossing is resolved upstairs in the
covering in the frame of the two curves
(`Skein.IsLatticeCover.exists_isSkeinTriple_isotopicB`).  Intersection number two, the source's
case `p = 2`, is the product of the curves `u + u'` and `u - u'` for `det u u' = 1`
(`Skein.TorusProductToSum.exists_half_of_det_eq_neg_two`), computed in
`Skein.curveClass_torusCurve_add_mul_sub_of_det_eq_one` from
`Skein.IsLatticeCover.mk_doubleCross`: through the covering whose deck group is the
checkerboard lattice the two crossings are resolved one after the other
(`Skein.exists_mixedBand`); two of the four states are pairs of parallel curves, and each of
the other two is a trivial loop, of class `-(A² + A⁻²)`
(`Skein.IsLatticeCover.exists_mk_gridSet_loopState`, `Skein.IsLatticeCover.mk_loopBand`).
(3) The ground ring is any commutative ring with a unit `A`, where the source has the complex
numbers and a non-zero `t`. -/
theorem torusThreaded_mul_torusThreaded_proved (R : Type*) [CommRing R] (A : Rˣ) (p q r s : ℤ) :
    torusThreaded R A (p, q) * torusThreaded R A (r, s) =
      ((A ^ (p * s - q * r) : Rˣ) : R) • torusThreaded R A (p + r, q + s) +
        ((A ^ (-(p * s - q * r)) : Rˣ) : R) • torusThreaded R A (p - r, q - s) :=
  torusThreaded_mul_torusThreaded_of_basis R A
    (fun _ _ _ _ h => curveClass_torusCurve_mul_of_det_eq_one R A h)
    (fun _ _ _ _ h => curveClass_torusCurve_add_mul_sub_of_det_eq_one R A h) p q r s

/- In the statements file the real line is a manifold as an additive Lie group, the plane of the
torus is finite dimensional because it is Noetherian as a product, and the field of real numbers
is Noetherian as a simple module. The imports of this file add equal instances which would be
found first: the real line as a smooth ring, finiteness of a product, and the regular rings. The
priorities below restore the order of the statements file for the next theorem: its type is then
the type of the statement term for term, and not only up to unfolding of instances. -/
attribute [local instance high] ContMDiffAdd.toIsManifold IsSimpleModule.instIsNoetherian in
attribute [local instance 0] Module.Finite.prod in
/-- The theorem of Frohman and Gelca: exactly one isomorphism of algebras from the skein algebra
of the torus onto the subalgebra of the quantum torus fixed by the involution `σ` sends the
curve of slope `(p, q)`, for all coprime `p` and `q`, and the threaded element `(p, q)_T`, for
all integers `p` and `q`, to `e (p, q) + e (-p, -q)`; and these symmetric elements of the quantum
torus multiply by the product-to-sum formula.

Route: Frohman and Gelca, Theorem 2: the map is a homomorphism by Theorem 1 and the same
product-to-sum formula in the quantum torus, and it is an isomorphism because it carries a basis
to a basis.  The formula in the quantum torus is `Skein.QuantumTorus.threaded_mul_threaded`; the
one in the skein algebra is Theorem 1, in the form `Skein.torusThreaded_isThreadedFamily` (from
`Skein.torusThreaded_mul_torusThreaded_of_basis` and the two products of curves crossing once
and twice, `Skein.curveClass_torusCurve_mul_of_det_eq_one` and
`Skein.curveClass_torusCurve_add_mul_sub_of_det_eq_one`).  The basis of the
symmetric elements, the unit and `e (p, q) + e (-p, -q)` for `p > 0`, or `p = 0` and `q > 0`, is
`Skein.TorusProductToSum.exists_basis_symmetricSubalgebra`; the same family of the skein algebra
is `Skein.exists_basis_repFamily_torusThreaded`.  An algebra with such a basis maps to every
algebra with a family obeying the formula (`Skein.TorusProductToSum.exists_algHom_of_basis`);
the two maps so obtained are inverse to each other, and an isomorphism with these values on the
threaded elements is determined on the basis
(`Skein.exists_algEquiv_symmetricSubalgebra_detForm_of_span`).
Departures.  (1) The source takes the basis of the skein algebra of the torus from the
literature; it is proved here.  Spanning has two steps.  First, the classes of the links of the
torus, framed vertically, span the skein algebra (`Skein.span_curveClass_torus_eq_top`): a
framed link of the thickened torus lifts to bands of `ℝ³` which are periodic under the lattice
`ℤ² × 0` (`Skein.Shadow.exists_isBandFamilyMod_torusCover`); it is moved until its cores
project regularly to the plane (`Skein.Shadow.exists_isotopic_isRegularCores`) and replaced by
the thin flat band over its cores, a diagram (`Skein.Shadow.exists_isDiagram_of_isRegularCores`),
at the cost of a power of `-A³`
(`Skein.IsLatticeCover.exists_zpow_smul_mk_eq_of_core_eq`); a crossing of a diagram is brought
to standard position (`Skein.Shadow.exists_isStandardAt`) and resolved by the skein relation,
its two smoothings being diagrams with fewer crossings
(`Skein.Shadow.IsStandardAt.exists_isDiagram_smoothing`, `Skein.Shadow.exists_resolve`); and a
diagram without crossings is a link of the torus framed vertically
(`Skein.Shadow.exists_link_mk_eq_curveClass`).  Second, the class of every link of the torus is
a combination of the unit and of the threaded elements
(`Skein.curveClass_mem_span_repFamily_torusThreaded`), with no classification of the curves of
the torus up to isotopy: a component lifts to a curve of the plane, in the coordinates of an
integer frame, which closes up or advances by one period
(`Skein.exists_isPlanarLift_component`); the span of the classes of the framed knots along a
core does not change along a smooth family of cores
(`Skein.coreKnotSpan_eq_of_isCoreFamily`); such families join the lifted curve to the first
axis (`Skein.IsPlanarLift.coreKnotSpan_eq_axis`), where every class is a multiple of the curve
of the slope of the frame (`Skein.coreKnotSpan_axis_le`), or to a small circle
(`Skein.IsPlanarLift.coreKnotSpan_eq_squashedCircle`), where every class is a multiple of the
unit (`Skein.coreKnotSpan_squashedCircle_le`); the product over the components is expanded by
the product-to-sum formula (`Skein.IsThreadedFamily.mul_mem_span_repFamily`).
Independence uses no invariant of links of the thickened torus.  Over the field of fractions of
`ℤ[T;T⁻¹]` the quantum torus is a simple ring, `T` not being a root of unity
(`Skein.QuantumTorus.isSimpleRing`), hence so is its symmetric part, `2` being invertible
(`Canon.isSimpleRing_of_involution_fixed`,
`Skein.QuantumTorus.isSimpleRing_symmetricSubalgebra_detForm`), and the homomorphism from the
symmetric part to the skein algebra is injective as soon as the skein algebra is not zero
(`Skein.QuantumTorus.injective_of_ringHom_symmetricSubalgebra_detForm`).  It is not zero
because the thickened torus embeds in `ℝ³`, where the Kauffman bracket of the empty link is `1`
(`Skein.nontrivial_skeinAlgebra_torus`, from `Skein.SkeinModule.bracket`).  Independence
descends to `ℤ[T;T⁻¹]` along the change of coefficients `Skein.SkeinAlgebra.coeffHom`
(`Skein.linearIndependent_repFamily_torusThreaded_laurent`), and the basis over `ℤ[T;T⁻¹]`
is carried to every ring and unit by `Skein.SkeinModule.baseChangeEquiv`.
(2) The ground ring is any commutative ring with a unit `A`, where the source has the complex
numbers and a non-zero `t`.
(3) The second part of the statement is `Skein.QuantumTorus.threaded_mul_threaded` at the form
`Skein.detForm`. -/
theorem exists_algEquiv_symmetricSubalgebra_detForm_proved (R : Type*) [CommRing R] (A : Rˣ) :
    (∃! Υ : SkeinModule (thickenedOrientation Surface.torusOrientation) R A ≃ₐ[R]
        QuantumTorus.symmetricSubalgebra (R := R) A detForm,
      (∀ (p q : ℤ) (h : IsCoprime p q),
        Υ (curveClass Surface.torusOrientation R A (Set.range (torusSlopeCurve p q h))) =
          QuantumTorus.threaded A detForm (p, q)) ∧
      ∀ p q : ℤ, Υ (torusThreaded R A (p, q)) = QuantumTorus.threaded A detForm (p, q)) ∧
    ∀ a b c d : ℤ,
      QuantumTorus.threaded (R := R) A detForm (a, b) * QuantumTorus.threaded A detForm (c, d) =
        ((A ^ (a * d - b * c) : Rˣ) : R) • QuantumTorus.threaded A detForm (a + c, b + d) +
          ((A ^ (b * c - a * d) : Rˣ) : R) • QuantumTorus.threaded A detForm (a - c, b - d) :=
  exists_algEquiv_symmetricSubalgebra_detForm_of_span
    (span_repFamily_torusThreaded_eq_top _ _ (span_curveClass_torus_eq_top _ _)) R A

end Skein
