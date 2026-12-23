/-
Proof of the theorem on the centre and the Azumaya locus of the skein algebra of a closed surface
at a root of unity.
-/
import Canon.Skein.AzumayaLocus.Statements
import Canon.Lemmas.Skein.Centre.Assembly
import Canon.Lemmas.Skein.Centre.GenusSplit
import Canon.Lemmas.Skein.ClosedDomain.ClosedModel
import Canon.Lemmas.Skein.Domain.Assembly

/-!
# The centre and the Azumaya locus of the skein algebra of a closed surface: proof

The statement is assembled in
`Skein.SkeinAlgebra.center_eq_range_and_dense_azumayaLocus_of_forall_injective` from two facts
about the closed surface `S`:

* every Chebyshev–Frobenius homomorphism `K_ε(S) → K_ζ(S)` of level `N` is injective with the
  centre of `K_ζ(S)` in its image, `Skein.SkeinAlgebra.injective_and_center_le_range_of_isOfType`;
* `K_ζ(S)` is affine almost Azumaya,
  `Skein.SkeinAlgebra.isAffineAlmostAzumaya_of_isOfType_of_closed`, fed with the closed surfaces of
  genus at least two, `Skein.SkeinAlgebra.exists_noZeroDivisors_complex_of_two_le`.
-/

open scoped Manifold ContDiff

namespace Skein

attribute [local instance 2000] ContMDiffAdd.toIsManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]

/-- **The centre and the Azumaya locus of the skein algebra of a closed surface** at a root of
unity: the Chebyshev–Frobenius homomorphism identifies the functions on the character variety with
the centre, and the Azumaya locus is open and dense.

Route: the source recalls the statement from the literature: the central subalgebra of
functions on the character variety from Bonahon and Wong, and from Frohman, Kania-Bartoszyńska and
Lê, *Unicity for representations of the Kauffman bracket skein algebra* ([FKBL19]), that it is the
whole centre (their Theorem 4.1) and that the Azumaya locus is open and dense (their Theorem 2).
The proof here follows [FKBL19]; the lemmas that stand for its steps and for the results it quotes:

the order of `ζ` is `N` or `2 N` with `N` odd (`odd_orderOf_pow_four`), so `ζ ^ (2 N) = 1`
(`pow_two_mul_orderOf_pow_four`) and `ε` is `1` or `-1`; the skein algebra at `-1` is the
coordinate ring of the character variety, by the theorem of Bullock and of Przytycki and Sikora,
`Skein.SkeinAlgebra.exists_algEquiv_characterCoordinateRing_neg_one`; the skein algebra at `1` is
carried to it by Barrett's isomorphism of a spin structure,
`Skein.SkeinAlgebra.exists_spinStructureB_algEquiv_one_neg_one`, and every spin structure is
reached by the twist of the coordinate ring by a homomorphism to `{1, -1}`,
`CharacterVariety.exists_algEquiv_characterCoordinateRing_signTwist`, which gives
`Skein.SkeinAlgebra.exists_algEquiv_characterCoordinateRing_one`; the two cases are put together in
`Skein.SkeinAlgebra.commutative_and_exists_algEquiv_characterCoordinateRing`;

[FKBL19, Theorem 3.8 (a), (b)], the Chebyshev–Frobenius homomorphism of Bonahon and Wong in the
skein-theoretic form of Lê: existence is `Skein.KCF.exists_algHom_isChebyshevFrobenius`, uniqueness
`Skein.IsChebyshevFrobenius.eq`, and the image is central since `ζ ^ (2 N) = 1`,
`Skein.KCF.mem_center_of_isChebyshevFrobenius`;

[FKBL19, Theorem 4.1] for a closed surface, with the injectivity of `Ch` that Theorem 3.8 (a)
quotes: the sphere, whose skein algebra is `ℂ`, is
`Skein.SkeinAlgebra.injective_and_range_eq_center_of_isOfType_sphere`; the torus, which the source
draws from the product-to-sum formula of Frohman and Gelca, is
`Skein.SkeinAlgebra.injective_and_range_eq_center_of_isOfType_torus`, through the Frobenius
homomorphism of the symmetric part of the quantum torus
(`Skein.QuantumTorus.range_frobeniusSymmetric_detForm`); genus at least two (§4.3–4.6) is
`Skein.SkeinAlgebra.exists_closedModel_injective_and_center_le_range` for one closed surface of
each genus (the pants instance `Skein.SkeinAlgebra.injective_and_center_le_range_of_pantsPattern`
on the model), carried to the given surface by an orientation-preserving diffeomorphism
(`Surface.exists_diffeomorph_of_isOfType_punctured`,
`Skein.SkeinAlgebra.mapAlgEquiv_chebyshevFrobenius`,
`Skein.SkeinAlgebra.mapAlgEquiv_mem_center_iff`) in
`Skein.SkeinAlgebra.injective_and_center_le_range_of_isOfType`.

For the model surface, triangulated by a pants pattern (`Surface.PantsPattern.exists_pantsModel`),
the diagrams are taken in normal position on the complement of the vertices.  The part of the
triangular diagrams of §4.6 is played by the curves whose edge numbers lie in the cone
`Surface.PantsPattern.coneVectors`, with the smaller set
`Surface.PantsPattern.triangularConeVectors` of the edge numbers that are positive on the pants
curves and satisfy the triangle inequalities; the degree (4.18) is the first entry of
`Surface.PantsPattern.coneDegree`, and the Dehn–Thurston coordinates are the key
`Surface.PantsPattern.coneKey`, the numbers on the pants curves and a twist number at each: the
parametrisation of the diagrams by these coordinates (§3.5) enters through
`Surface.IdealTriangulation.IsNormalCurve.isSmoothMulticurve_image_val_of_triangularCone`,
`Surface.IdealTriangulation.IsNormalCurve.apply_inl_le_and_sum_le_of_triangularCone`,
`Surface.IdealTriangulation.IsNormalCurve.coneKey_eq_of_triangularCone` (the curves of the
triangular cone are multicurves of least degree in their isotopy class, with a key that depends on
the class alone) and `Skein.curveClass_image_val_eq_of_coneKey` (two curves of the cone with one
key have one class);

Theorem 3.19 (finitely many diagrams are triangular in suitable coordinates) is
`Skein.exists_diffeo_forall_mem_coneVectors`, used in the form
`Skein.SkeinAlgebra.exists_algEquiv_algEquiv_forall_smoothIsotopic_coneVectors`, with
`Surface.PantsPattern.exists_nsmul_omegaVector_add_mem`: a diagram of the cone becomes triangular
when a fixed triangular diagram is added to it often enough;

Proposition 4.9 (the product of two triangular diagrams up to lower terms, and the factor by which
the two orders differ) is `Skein.exists_curveClass_image_val_mul_sub_smul_mem_span_and_swap`, with
the edge form computed on the cone in `Surface.PantsPattern.edgeForm_side_eq_of_cone`;

Lemma 4.8 with Proposition 3.11, and Proposition 4.11 (a triangular diagram whose commutation
factors with the triangular diagrams are trivial is the `m`-th power of a triangular diagram):
`Surface.orderOf_dvd_edgeForm_of_zpow_eq` turns the triviality of the factors into a divisibility
of the edge form, `Surface.PantsPattern.dvd_coneKey_of_forall_dvd_edgeForm` into the divisibility
of the key by `m`, and `Surface.PantsPattern.exists_mem_coneVectors_coneKey_nsmul_eq` gives the
diagram of the cone with the key divided by `m`;

the leading term of `Ch(β)` is `β ^ m`, because `T_m` is monic and the parallel copies of a
triangular diagram are triangular:
`Skein.IsChebyshevFrobenius.exists_isNormalCurve_nsmul_sub_mem_span`, with
`Surface.PantsPattern.nsmul_mem_coneVectors` and
`Surface.IdealTriangulation.IsNormalCurve.mem_coneVectors_of_subset`;

Lemmas 4.5 and 4.6 and the induction that ends the proof (subtract the images under `Ch` of the
roots of the leading diagrams) are `Skein.GradedDomain.center_le_of_leading_lift`, and the
injectivity of `Ch` is `Skein.GradedDomain.injective_of_leading_lift`, both applied to the normal
curves in `Skein.SkeinAlgebra.injective_and_center_le_range_of_leading_isNormalCurve`;

[FKBL19, Theorem 2] (Theorem 6.1), from the unicity theorem of §2 (Theorems 2.6 and 2.7), Theorem
5.1 (the skein algebra is finitely generated over its centre), Bullock's theorem that it is
finitely generated and Theorem 3.10 (no zero divisors; Bonahon and Wong, Przytycki and Sikora): the
Azumaya locus of an affine almost Azumaya algebra over `ℂ` is open, dense and not empty,
`Unicity.isOpen_dense_nonempty_azumayaLocus` (from
`Unicity.mem_azumayaLocus_iff_isAzumaya_atPrime`, `Unicity.isOpen_setOf_isAzumaya_atPrime_center`
and `Unicity.dense_setOf_isAzumaya_atPrime_center`), and the skein algebra of the closed surface is
affine almost Azumaya by `Skein.SkeinAlgebra.isAffineAlmostAzumaya_of_isOfType_of_closed` with
`Skein.SkeinAlgebra.exists_noZeroDivisors_complex_of_two_le`, as for the unicity theorem of the
skein algebra;

all is assembled in
`Skein.SkeinAlgebra.center_eq_range_and_dense_azumayaLocus_of_forall_injective`.

Departures: no associated graded algebra is formed; the leading terms are taken in the skein
algebra itself, for lifts of the basis of multicurves to curves in normal position with their edge
numbers, a degree and a key (the setting of `Skein.GradedDomain.noZeroDivisors_of_leading_lift`),
and Lemma 4.6 becomes the comparison of one coefficient in
`Skein.GradedDomain.commutator_eq_one_of_forall_deg_le`.

The Dehn–Thurston coordinates of a pants decomposition with a dual graph are replaced by the edge
numbers of a triangulation of the surface by a pants pattern, on the complement of its vertices,
where the product of two curves in normal position is known from the quantum trace; the classes of
the closed surface are reached by filling the vertices.  For Theorem 3.19 the pattern is kept and
the diagrams are moved by a diffeomorphism, a product of twists, whose automorphisms of the two
skein algebras commute with `Ch`; they are moved into the cone, not into its triangular part, and
the leading terms are compared after multiplication by a power of a fixed triangular diagram.  Lemma
4.10 is not needed, the order of `ζ` not being divisible by `4`.  The injectivity of `Ch`, which
the source quotes from Bonahon and Wong, is proved here for closed surfaces: by leading terms in
genus at least two, by the quantum torus in genus one.

Barrett's isomorphism is built for the spin structure of an immersion of the surface in
three-space, and the other spin structures are reached by the twist of the coordinate ring.  The
conclusion (1) is stated for every isomorphism `ψ` and every Chebyshev–Frobenius homomorphism, and
(2) in the maximal spectrum of the centre, as the Convention line of the statement says. -/
theorem SkeinAlgebra.center_eq_range_and_dense_azumayaLocus_proved [ConnectedSpace S]
    [Fact (Module.finrank ℝ E = 2)]
    (o : Manifold.Orientation I S)
    {g : ℕ} (hS : Surface.IsOfType S g 0 0) (x₀ : S) (ζ : ℂˣ) (hζ : IsOfFinOrder ζ)
    (h4 : ¬ 4 ∣ orderOf ζ) {N : ℕ} (hN : N = orderOf (ζ ^ 4)) {ε : ℂˣ} (hε : ε = ζ ^ (N ^ 2)) :
    (ε = 1 ∨ ε = -1) ∧
    (∀ a b : SkeinModule (thickenedOrientation o) ℂ ε, a * b = b * a) ∧
    (∃ ψ : SkeinModule (thickenedOrientation o) ℂ ε ≃ₐ[ℂ]
        CharacterVariety.characterCoordinateRing (FundamentalGroup S x₀),
      ε = -1 → ∀ c : C(Circle, S), Function.Injective c →
        ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => c (Circle.exp t)) →
        (∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => c (Circle.exp t)) t ≠ 0) →
        ∀ γ : FundamentalGroup S x₀, FundamentalGroup.RepresentsLoop γ c →
          (ψ (curveClass o ℂ ε (Set.range c)) :
              CharacterVariety.characterSet (FundamentalGroup S x₀) → ℂ) =
            -CharacterVariety.traceFunction γ) ∧
    (ε = 1 → ∀ (v₀ : Manifold.PuncturedTangentBundle I S) (ξ : Surface.SpinStructureB I S v₀),
      ∃ ψ : SkeinModule (thickenedOrientation o) ℂ ε ≃ₐ[ℂ]
          CharacterVariety.characterCoordinateRing (FundamentalGroup S x₀),
        ∀ c : C(Circle, S), Function.Injective c →
          ∀ (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => c (Circle.exp t)))
            (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => c (Circle.exp t)) t ≠ 0)
            (γ : FundamentalGroup S x₀)
            (h : FundamentalGroup (Manifold.PuncturedTangentBundle I S) v₀),
            FundamentalGroup.RepresentsLoop γ c →
            FundamentalGroup.RepresentsLoop h
              (Manifold.PuncturedTangentBundle.tangentLift c hc hreg) →
            (ψ (curveClass o ℂ ε (Set.range c)) :
                CharacterVariety.characterSet (FundamentalGroup S x₀) → ℂ) =
              ((ξ.toMonoidHom h : ℤˣ) : ℤ) • CharacterVariety.traceFunction γ) ∧
    (∃ Ch : SkeinModule (thickenedOrientation o) ℂ ε →ₐ[ℂ]
        SkeinModule (thickenedOrientation o) ℂ ζ,
      IsChebyshevFrobenius N Ch.toLinearMap) ∧
    (∀ (ψ : SkeinModule (thickenedOrientation o) ℂ ε ≃ₐ[ℂ]
        CharacterVariety.characterCoordinateRing (FundamentalGroup S x₀))
      (Ch : SkeinModule (thickenedOrientation o) ℂ ε →ₐ[ℂ]
        SkeinModule (thickenedOrientation o) ℂ ζ),
      IsChebyshevFrobenius N Ch.toLinearMap →
      Function.Injective (Ch.comp ψ.symm.toAlgHom) ∧
      (Ch.comp ψ.symm.toAlgHom).range =
        Subalgebra.center ℂ (SkeinModule (thickenedOrientation o) ℂ ζ)) ∧
    IsOpen (Algebra.azumayaLocus ℂ (SkeinModule (thickenedOrientation o) ℂ ζ)) ∧
    Dense (Algebra.azumayaLocus ℂ (SkeinModule (thickenedOrientation o) ℂ ζ)) ∧
    (Algebra.azumayaLocus ℂ (SkeinModule (thickenedOrientation o) ℂ ζ)).Nonempty :=
  SkeinAlgebra.center_eq_range_and_dense_azumayaLocus_of_forall_injective o hS x₀ ζ hζ h4 hN hε
    (SkeinAlgebra.injective_and_center_le_range_of_isOfType o hS ζ h4 hN hε)
    (SkeinAlgebra.isAffineAlmostAzumaya_of_isOfType_of_closed ζ hζ
      (SkeinAlgebra.exists_noZeroDivisors_complex_of_two_le ζ) o hS)

end Skein
