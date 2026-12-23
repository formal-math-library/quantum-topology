/-
The presentation of the skein algebra of the torus as a quotient of the skein algebra of the
once-punctured torus: proof.
-/
import Canon.Skein.TorusCapping.Statements
import Canon.Lemmas.Skein.Punctured.CappingTheorem
import Canon.Lemmas.Skein.Punctured.Line

/-!
# The skein algebra of the torus as a quotient of that of the once-punctured torus: proof

The plane without the integer lattice covers the once-punctured torus, and a simple closed curve
lifts to a curve of the plane which closes up modulo the lattice, with a period in `ℤ × ℤ`.  Two
curves which cross once have periods of determinant `±1`; the curves crossing both once are the
curves whose period is the sum or the difference of the two periods, and a curve is determined
up to isotopy by its period up to sign.  So the theorem reduces to statements on the classes
`x_u` of the straight lines of coprime slopes `u` and on the class `∂` of the loop round the
puncture: the product rule `x_u x_v = A x_(u + εv) + A⁻¹ x_(u - εv)` for `det (u, v) = 1`, and
the identity which expresses `∂ + A² + A⁻²`, up to a unit, by the element of the theorem.  Both
are read off from resolutions of one and of two crossings of straight lines.  The basis of the
monomials `∂ ^ m * x_u ^ k` then gives the generators, and, since filling the puncture maps the
monomials without `∂` to a basis of the skein algebra of the torus and `∂` to `-A² - A⁻²`, the
kernel.  The presentations by generators and relations, of the skein algebra of the torus and
then of that of the punctured torus, are deduced from the product-to-sum formula of the torus.
The theorem in the plane is `Skein.Punctured.exists_capping`.
-/

open scoped Manifold ContDiff

namespace Skein

attribute [local instance high] ContMDiffAdd.toIsManifold IsSimpleModule.instIsNoetherian in
attribute [local instance 0] Module.Finite.prod instIsManifoldOfNatWithTopENatOfMinSmoothness_1
  instIsManifoldOfNatWithTopENatOfMinSmoothness CompletePartialOrder.toOrderBot in
/-- **Bullock–Przytycki presentation of the skein algebra of the torus**: proof of
`Skein.skeinAlgebra_torus_quotient_puncturedTorus`.

Route: Bullock and Przytycki (Theorem 2.3 with the proof of Theorem 2.1) resolve the crossing of
`x₁ x₂` (their equation (1)) and the two crossings of `z x₃` (equation (2.2), which contains the
loop `∂` round the puncture), generate all curves from `x₁`, `x₂`, `x₃` along the triangles of
slopes, and observe that filling the puncture is onto, sends `∂` to `-A² - A⁻²`, and that a
relation which is no multiple of `∂ + A² + A⁻²` would be a relation among the standard basis of
the torus; eliminating `z` expresses `∂` in the generators.  The proof follows this route in the
plane without the integer lattice, which covers the punctured torus
(`Skein.Punctured.exists_capping_link`, `Skein.Punctured.exists_capping`).  Departures.
(1) Curves: a simple closed curve is lifted to a curve of the plane closing up modulo the
lattice (`Skein.Punctured.exists_isPLoop_of_link`); two curves crossing once have periods of
determinant `±1` (`Skein.Punctured.det_eq_one_or_neg_one_of_crossOnce`); the two curves crossing
both once, which the source takes from the picture, are built in tubes of the two curves
(`Skein.Punctured.exists_isPLoop_crossOnce`, with the smooth criterion
`Skein.Punctured.crossOnce_pSet_of_transverse`); and that there are exactly two up to isotopy
comes from the classification of the simple closed curves by their periods
(`Skein.Punctured.IsPLoop.isotopic_of_eq_or_eq_neg`,
`Skein.Punctured.IsPLoop.not_isotopic_of_det_ne_zero`,
`Skein.Punctured.IsPLoop.pClass_eq_slopeClass`).
(2) Equations (1) and (2.2) are `Skein.Punctured.exists_sign_unit_slopeClass_relations`, with
a unit `c` in front of `∂ + A² + A⁻²` where the source has `1`; this is enough for the ideal
(`TwoSidedIdeal.span_singleton_neg_smul_eq`).  Instead of reading the states of the resolutions
from a picture, the products of two straight lines are resolved in standard charts at their
crossings (`Skein.Punctured.exists_isStd_slopeClass_mul_slopeClass`,
`Skein.Punctured.exists_isStd_slopeClass_mul_slopeClass_two`): every state is a multiple of a
monomial `∂ ^ m * x ^ k`, the state of the second product inside a cell is a scalar
(`Skein.Punctured.pClass_mem_span_one_of_no_wall`) and its state round the puncture is a unit
times `∂` (`Skein.Punctured.IsPLoop.pClass_eq_punctureClass_of_round`).  The coefficients are
then found by filling the puncture, where the two products are known
(`Skein.Punctured.exists_algHom_torus_relations`, from the rules
`Skein.curveClass_torusCurve_mul_of_det_eq_one` and
`Skein.curveClass_torusCurve_add_mul_sub_of_det_eq_one` of the torus), over the Laurent
polynomials, where `A² + A⁻²` is no unit (`Skein.Punctured.slopeClass_mul_slopeClass_base`,
`Skein.Punctured.exists_unit_relator_base`,
`Skein.Punctured.exists_sign_unit_slopeClass_relations_laurent`); they are carried to every pair
of slopes by the automorphisms of the lattice (`Skein.Punctured.linAlgEquiv`) and to every ring
by the change of coefficients (`Skein.SkeinAlgebra.coeffHom`).
(3) Generators and kernel follow the source, whose standard basis is taken in the form of the
monomials `∂ ^ m * x ^ k`; they span (`Skein.Punctured.span_range_mono`) and are linearly
independent (`Skein.Punctured.linearIndependent_mono`).  The triangles of slopes are walked by
the integer matrices of determinant one, so that the product rule gives the class of every line
from three (`Skein.Punctured.mem_of_isCoprime_of_productToSum`), and (2.2) gives `∂`
(`Skein.Punctured.adjoin_slopeClass_eq_top`).  Filling the puncture is onto
(`Skein.Punctured.surjective_mapAlgHom_val`), and the monomials without `∂` go to linearly
independent elements of the skein algebra of the torus
(`Skein.Punctured.surjective_and_linearIndependent_of_map_slopeClass`), so the kernel is
generated by `∂ + A² + A⁻²` (`Skein.Punctured.ker_mapAlgHom_val`).  The isomorphism of the
quotient is `TwoSidedIdeal.exists_algEquiv_quotient_of_ker_eq`.
(4) The presentation by three generators and four relations is Przytycki's form of the theorem
(Theorem IX.9.6(2) of his survey); it is proved here on the torus, before the presentation of
the skein algebra of the punctured torus, which is deduced from it in (5).
The images of `x₁`, `x₂`, `x₃` are the threaded elements `u_T`, `v_T`, `(u + v)_T` of a basis
`u`, `v` of the lattice, for the standard orientation of the torus or, after the exchange of
the two factors, for its opposite (`Skein.Punctured.presentation_mapAlgHom_val`,
`Skein.Punctured.presentation_of_slopeClass_mul`).  The threaded elements and the unit form a
basis which multiplies by the product-to-sum formula, so the four relations hold
(`Skein.TorusProductToSum.IsThreadedFamily.torusRelations`) and the three elements generate
(`Skein.TorusProductToSum.IsThreadedFamily.mem_adjoin`).  In any algebra with three elements
obeying the four relations the monomials `x ^ a * y ^ b * w ^ c` with `a b c = 0` span the
polynomials in the three elements (`Skein.TorusProductToSum.TorusRelations.adjoin_le_span`):
the deformed commutators sort a product up to shorter products and the fourth relation removes
`x y w`.  In the skein algebra of the torus these monomials are linearly independent
(`Skein.TorusProductToSum.IsThreadedFamily.linearIndependent_normalMonomial`): for the norm
`max (|p|, |q|, |p - q|)` of `(p, q)` each of them has one leading threaded element, and the
leading elements are different.  So a relation among the three elements is a consequence of the
four (`Skein.TorusProductToSum.IsThreadedFamily.presentation_of_basis`), and the quotient of the
free algebra maps isomorphically
(`Skein.TorusProductToSum.exists_algEquiv_quotient_of_presentation`).
(5) The presentation of the skein algebra of the punctured torus by the three deformed
commutators is Theorem 2.1 of Bullock and Przytycki (Theorem IX.9.6(1) of the survey).  The
source sorts a relation by the commutators into the monomials `x₁ ^ i * x₂ ^ j * x₃ ^ k` and
proves these linearly independent by specialising to `A = -1`, where the skein algebra is the
polynomial ring in three variables.  Here the independence comes from the torus instead.  The
commutators (`Skein.Punctured.slopeClass_deformed_commutators`) exchange two neighbours of a
product up to a power of `A` and shorter products
(`Skein.TorusProductToSum.CommutatorRelations.word_perm`), so the sorted monomials span
(`Skein.TorusProductToSum.CommutatorRelations.genSpan_pow_le`), and a sorted monomial
`x₁ ^ (a + m) * x₂ ^ (b + m) * x₃ ^ (c + m)` is, up to a unit and shorter products,
`r ^ m * (x₁ ^ a * x₂ ^ b * x₃ ^ c)` with `r` the element of the theorem
(`Skein.TorusProductToSum.CommutatorRelations.monomial_sub_mem`); hence the products
`r ^ m * (x₁ ^ a * x₂ ^ b * x₃ ^ c)` with `a b c = 0` span
(`Skein.TorusProductToSum.CommutatorRelations.adjoin_le_span`).  They are linearly independent
(`Skein.TorusProductToSum.linearIndependent_pow_mul`): `r` is a unit multiple of
`∂ + A² + A⁻²`, so multiplication by `r` is injective by the basis of the monomials
`∂ ^ m * x ^ k` (`Skein.Punctured.injective_punctureClass_add_mul`), the filling of the puncture
kills `r`, and it sends the monomials with `a b c = 0` to linearly independent elements of the
skein algebra of the torus, by the presentation of (4)
(`Skein.linearIndependent_normalMonomial_of_ker_le_span`).  So a relation among `x₁`, `x₂`, `x₃`
is a consequence of the three commutators
(`Skein.TorusProductToSum.CommutatorRelations.presentation`,
`Skein.Punctured.presentation_slopeClass`, `Skein.Punctured.capping_slopeClass`), and the
quotient of the free algebra maps isomorphically
(`Skein.TorusProductToSum.exists_algEquiv_quotient_of_commutatorPresentation`). -/
theorem skeinAlgebra_torus_quotient_puncturedTorus_proved
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle))
    (o' : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus)
    (ho : o'.Preserves o (Subtype.val : Surface.puncturedTorus → Circle × Circle))
    (R : Type*) [CommRing R] (A : Rˣ)
    (K₁ K₂ : Knot.Link ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus 1)
    (h₁₂ : Surface.CrossOnce K₁.carrier K₂.carrier)
    (x₁ x₂ : SkeinModule (thickenedOrientation o') R A)
    (hx₁ : x₁ = curveClass o' R A K₁.carrier) (hx₂ : x₂ = curveClass o' R A K₂.carrier) :
    ∃ K₃ K₄ : Knot.Link ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus 1,
      Surface.CrossOnce K₃.carrier K₁.carrier ∧ Surface.CrossOnce K₃.carrier K₂.carrier ∧
      Surface.CrossOnce K₄.carrier K₁.carrier ∧ Surface.CrossOnce K₄.carrier K₂.carrier ∧
      ¬ Surface.IsotopicB K₃.carrier K₄.carrier ∧
      (∀ K : Knot.Link ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus 1,
        Surface.CrossOnce K.carrier K₁.carrier → Surface.CrossOnce K.carrier K₂.carrier →
          Surface.IsotopicB K.carrier K₃.carrier ∨ Surface.IsotopicB K.carrier K₄.carrier) ∧
      ∃ x₃ z : SkeinModule (thickenedOrientation o') R A,
        x₃ = curveClass o' R A K₃.carrier ∧ z = curveClass o' R A K₄.carrier ∧
        x₁ * x₂ = (A : R) • x₃ + ((A⁻¹ : Rˣ) : R) • z ∧
        Algebra.adjoin R {x₁, x₂, x₃} = ⊤ ∧
        (∃ J : TwoSidedIdeal (FreeAlgebra R (Fin 3)),
          J = TwoSidedIdeal.span
            {(A : R) • (FreeAlgebra.ι R 0 * FreeAlgebra.ι R 1) -
                ((A⁻¹ : Rˣ) : R) • (FreeAlgebra.ι R 1 * FreeAlgebra.ι R 0) -
                ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) • FreeAlgebra.ι R 2,
              (A : R) • (FreeAlgebra.ι R 1 * FreeAlgebra.ι R 2) -
                ((A⁻¹ : Rˣ) : R) • (FreeAlgebra.ι R 2 * FreeAlgebra.ι R 1) -
                ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) • FreeAlgebra.ι R 0,
              (A : R) • (FreeAlgebra.ι R 2 * FreeAlgebra.ι R 0) -
                ((A⁻¹ : Rˣ) : R) • (FreeAlgebra.ι R 0 * FreeAlgebra.ι R 2) -
                ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) • FreeAlgebra.ι R 1} ∧
          ∃ e : J.ringCon.Quotient ≃ₐ[R] SkeinModule (thickenedOrientation o') R A,
            e (J.ringCon.mk' (FreeAlgebra.ι R 0)) = x₁ ∧
            e (J.ringCon.mk' (FreeAlgebra.ι R 1)) = x₂ ∧
            e (J.ringCon.mk' (FreeAlgebra.ι R 2)) = x₃) ∧
        ∃ π : SkeinModule (thickenedOrientation o') R A →ₐ[R]
            SkeinModule (thickenedOrientation o) R A,
          π.toLinearMap = SkeinModule.map (thickenedOrientation o') (thickenedOrientation o) R A
            (Prod.map Subtype.val id) ∧
          Function.Surjective π ∧
          ∃ r : SkeinModule (thickenedOrientation o') R A,
            r = (A : R) ^ 2 • x₁ ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2 • x₂ ^ 2 + (A : R) ^ 2 • x₃ ^ 2 -
                (A : R) • (x₁ * x₂ * x₃) -
                algebraMap R (SkeinModule (thickenedOrientation o') R A)
                  (2 * (A : R) ^ 2 + 2 * ((A⁻¹ : Rˣ) : R) ^ 2) ∧
            TwoSidedIdeal.ker π = TwoSidedIdeal.span {r} ∧
            (∃ e : (TwoSidedIdeal.span {r}).ringCon.Quotient ≃ₐ[R]
                SkeinModule (thickenedOrientation o) R A,
              ∀ x, e ((TwoSidedIdeal.span {r}).ringCon.mk' x) = π x) ∧
            ∃ I : TwoSidedIdeal (FreeAlgebra R (Fin 3)),
              I = TwoSidedIdeal.span
                {(A : R) • (FreeAlgebra.ι R 0 * FreeAlgebra.ι R 1) -
                    ((A⁻¹ : Rˣ) : R) • (FreeAlgebra.ι R 1 * FreeAlgebra.ι R 0) -
                    ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) • FreeAlgebra.ι R 2,
                  (A : R) • (FreeAlgebra.ι R 1 * FreeAlgebra.ι R 2) -
                    ((A⁻¹ : Rˣ) : R) • (FreeAlgebra.ι R 2 * FreeAlgebra.ι R 1) -
                    ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) • FreeAlgebra.ι R 0,
                  (A : R) • (FreeAlgebra.ι R 2 * FreeAlgebra.ι R 0) -
                    ((A⁻¹ : Rˣ) : R) • (FreeAlgebra.ι R 0 * FreeAlgebra.ι R 2) -
                    ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) • FreeAlgebra.ι R 1,
                  (A : R) ^ 2 • FreeAlgebra.ι R 0 ^ 2 +
                      ((A⁻¹ : Rˣ) : R) ^ 2 • FreeAlgebra.ι R 1 ^ 2 +
                      (A : R) ^ 2 • FreeAlgebra.ι R 2 ^ 2 -
                    (A : R) • (FreeAlgebra.ι R 0 * FreeAlgebra.ι R 1 * FreeAlgebra.ι R 2) -
                    algebraMap R (FreeAlgebra R (Fin 3))
                      (2 * (A : R) ^ 2 + 2 * ((A⁻¹ : Rˣ) : R) ^ 2)} ∧
              ∃ e : I.ringCon.Quotient ≃ₐ[R] SkeinModule (thickenedOrientation o) R A,
                e (I.ringCon.mk' (FreeAlgebra.ι R 0)) = π x₁ ∧
                e (I.ringCon.mk' (FreeAlgebra.ι R 1)) = π x₂ ∧
                e (I.ringCon.mk' (FreeAlgebra.ι R 2)) = π x₃ := by
  -- the statement is kept as a hypothesis, so that the case analysis does not check it again
  refine (fun H : ∀ C : Prop, (_ → C) → C => H _ id) fun C hC => ?_
  obtain ⟨K₃, K₄, h31, h32, h41, h42, hni, hall, x₃, x₄, hx₃, hx₄, hprod, hgen, hfsurj, hfker,
    hsurj, hker, hpsurj, hpker⟩ := Punctured.exists_capping_link o' R A ho K₁ K₂ h₁₂ x₁ x₂ hx₁ hx₂
  exact hC ⟨K₃, K₄, h31, h32, h41, h42, hni, hall, x₃, x₄, hx₃, hx₄, hprod, hgen,
    TorusProductToSum.exists_algEquiv_quotient_of_commutatorPresentation A hfsurj hfker,
    SkeinAlgebra.mapAlgHom contMDiff_subtype_val Subtype.val_injective ho, rfl, hsurj, _, rfl,
    hker, TwoSidedIdeal.exists_algEquiv_quotient_of_ker_eq _ hsurj hker,
    TorusProductToSum.exists_algEquiv_quotient_of_presentation A hpsurj hpker⟩

end Skein
