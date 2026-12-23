/-
Tests of the meridian operator of a knot complement and of the finiteness of the localized skein
module.
-/
import Canon.Lemmas.Algebra.LocalizationPrincipalPrime
import Canon.Lemmas.Knot.SphereCable
import Canon.Lemmas.Skein.Augmentation
import Canon.Lemmas.Skein.MeridianBand
import Canon.Lemmas.Skein.MeridianOperator.Existence
import Canon.Lemmas.Skein.MeridianOperator.Orientation
import Canon.Lemmas.Skein.ModuleLift
import Canon.Lemmas.Skein.UnknotComplement.PowerBasis
import Canon.Manifold.Orientation.Sphere
import Canon.Skein.LocalizedModule.Sanity
import Canon.Skein.LocalizedSkein

/-!
# Tests of the localized skein module of a knot complement

The operator that adds a meridian is pinned down on the classes of all framed links: every
framed link of the complement lies outside some tube, and there its union with a meridian band
exists and has one component more.  Hence the operator is unique, and it is neither the identity
nor zero.  It exists for every knot, every orientation of the complement, every ring and every
unit: along the collar of the complement given by a tube of the knot it is the action of the
meridian `(1, 0)_T` of the boundary torus (`existsUnique_isMeridianOperator`,
`isMeridianOperator_collarAction_tubeCollar`).

The definition takes the skein module for the orientation that the complement has as an open
part of the 3-sphere.  This is no choice: for any orientation of the complement, the opposite
one included, the operator that adds a meridian on its skein module gives the same answer
(`isLocalizedFinite_iff_of_orientation`,
`hasFiniteLocalizedSkeinModule_iff_of_isMeridianOperator`,
`existsUnique_isMeridianOperator_and_hasFiniteLocalizedSkeinModule_iff`).
In terms of the skein module alone the condition says that finitely many elements generate it up
to polynomials in the operator which do not vanish identically at `t = -1`
(`hasFiniteLocalizedSkeinModule_iff_exists_finset`).  It holds when finitely many framed links,
with meridians added, span the skein module, and it always provides finitely many framed links
whose classes generate the localized module.

The sign of the image `-(M + M⁻¹)` of the meridian is no choice either: the condition is the
same when the variable acts by the opposite of the operator
(`hasFiniteLocalizedSkeinModule_iff_neg`).  The local ring `D̄` is a discrete valuation ring with
uniformizer `1 + t`, flat over `ℂ[t^{±1}][x]`, so that the condition says that the localized skein
module is a direct sum of finitely many copies of `D̄` and of quotients of `D̄` by powers of
`1 + t` (`isDiscreteValuationRing_and_hasFiniteLocalizedSkeinModule_iff_isSumOfCyclic`).

The trivial knot is the example.  The skein module of the complement of the great circle of the
3-sphere is free on the classes of the empty link with meridians added, for every orientation,
ring and unit (`exists_basis_pow_mk_empty_greatCircle`); so it is free of rank one over the
polynomial ring of the meridian, and the localized skein module of the unknot is free of rank
one over the local ring, on the class of the empty link
(`bijective_smul_of_mk_empty_greatCircle`, `exists_linearEquiv_localized_greatCircle`,
`hasFiniteLocalizedSkeinModule_unknot_and_exists_basis`).  Its skein module is not finitely
generated over `ℂ[t^{±1}]`: the condition bears on the localized module
(`hasFiniteLocalizedSkeinModule_unknot_and_not_finite`).

What fails.  The identity and zero add no meridian.  The skein module of the unknot complement
fails the finiteness over `ℂ[t^{±1}]` that the localization repairs.  When the skein module is
free over the polynomial ring of the meridian, the condition holds exactly when the rank is
finite (`hasFiniteLocalizedSkeinModule_iff_finite_of_basis`), so that a knot whose skein module
is free of infinite rank over that ring fails it
(`not_hasFiniteLocalizedSkeinModule_of_basis_of_infinite`); a free module of infinite rank over
`ℂ[t^{±1}][x]` is indeed not finitely generated after localization
(`Skein.LocalizedModuleSanity.not_isLocalizedFinite_finsupp`).  The skein module of no other
knot complement is computed here, and no knot is shown to fail the condition.
-/

namespace Skein.LocalizedSkeinSanity

open scoped Manifold
open Metric LaurentPolynomial

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {o : Manifold.Orientation (𝓡 3) K.complement} {R : Type*} [CommRing R] {A : Rˣ}

/-- A meridian operator is determined on the class of every framed link `L` of the complement:
for some tube `T` missed by `L` the union of `L` and of the meridian band of half-width `1` of `T`
is a framed link `L'`, it has one component more than `L`, and the class of `L` goes to the
class of `L'`. -/
theorem exists_apply_mk {μ : Module.End R (SkeinModule o R A)} (h : IsMeridianOperator K o A μ)
    (L : FramedLink (𝓡 3) K.complement) :
    ∃ (T : Knot.Tube K) (L' : FramedLink (𝓡 3) K.complement),
      Disjoint (Subtype.val '' (L : Set K.complement)) T.closedTube ∧
      Subtype.val '' (L' : Set K.complement) =
        Subtype.val '' (L : Set K.complement) ∪ T 0 '' (Set.Icc (-1) 1 ×ˢ sphere (0 : ℂ) 1) ∧
      L'.numComponentsB = L.numComponentsB + 1 ∧
      μ (SkeinModule.mk o R A L) = SkeinModule.mk o R A L' := by
  obtain ⟨T, hT⟩ := FramedLink.exists_tube_disjoint L
  have hπ : (1 : ℝ) < Real.pi := by linarith [Real.two_le_pi]
  obtain ⟨L', hL', hn⟩ := FramedLink.exists_union_meridianBand T 0 one_pos hπ L hT
  exact ⟨T, L', hT, hL', hn, h T 1 L L' one_pos hπ hT hL'⟩

/-- At most one endomorphism of the skein module adds a meridian. -/
theorem isMeridianOperator_unique {μ μ' : Module.End R (SkeinModule o R A)}
    (h : IsMeridianOperator K o A μ) (h' : IsMeridianOperator K o A μ') : μ = μ' := by
  refine LinearMap.ext_on_range (SkeinModule.span_range_mk o R A) fun L => ?_
  obtain ⟨T, hT⟩ := FramedLink.exists_tube_disjoint L
  have hπ : (1 : ℝ) < Real.pi := by linarith [Real.two_le_pi]
  obtain ⟨L', hL', -⟩ := FramedLink.exists_union_meridianBand T 0 one_pos hπ L hT
  rw [h T 1 L L' one_pos hπ hT hL', h' T 1 L L' one_pos hπ hT hL']

/-- **The operator that adds a meridian exists and is unique.**  For every knot of the 3-sphere,
every orientation of its complement, every commutative ring and every unit `A` of it, exactly
one endomorphism of the skein module of the complement adds a meridian. -/
theorem existsUnique_isMeridianOperator
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (o : Manifold.Orientation (𝓡 3) K.complement) {R : Type*} [CommRing R] (A : Rˣ) :
    ∃! μ : Module.End R (SkeinModule o R A), IsMeridianOperator K o A μ := by
  obtain ⟨μ, hμ⟩ := exists_isMeridianOperator K o A
  exact ⟨μ, hμ, fun μ' hμ' => isMeridianOperator_unique hμ' hμ⟩

/-- **The operator that adds a meridian is the action of the meridian of the boundary torus.**
A tube `T` of the knot gives the collar `((a, b), t) ↦ T (arg b, e^{-t} a)` of the complement, a
copy of the thickened torus whose first circle turns around the knot.  When this is a collar of
the end for the orientation `o`, the skein algebra of the torus acts on the skein module of the
complement, and the element `(1, 0)_T`, the class of the curve that turns once around the knot,
acts by adding a meridian.  For each orientation the collar is one for it or for the opposite
orientation (`Skein.isCollarOfEnd_tubeCollar_or_neg`). -/
theorem isMeridianOperator_collarAction_tubeCollar (T : Knot.Tube K)
    (h : IsCollarOfEnd Surface.torusOrientation o (tubeCollar T)) :
    IsMeridianOperator K o A (collarAction h R A (torusThreaded R A (1, 0))) :=
  isMeridianOperator_collarAction h R A

/-- **The action of the meridian adds a meridian**, and nothing else does: for every orientation of
the complement, every ring and every unit, the endomorphisms that send the class of each framed
link outside a tube to the class of its union with a meridian band of that tube are exactly the
action of the meridian of the boundary torus. -/
theorem isMeridianOperator_iff_eq_meridianOperator (μ : Module.End R (SkeinModule o R A)) :
    IsMeridianOperator K o A μ ↔ μ = meridianOperator K o R A :=
  isMeridianOperator_iff

/-- **The chosen tube is no choice.**  For every tube whose collar carries the orientation `o`,
the meridian of the boundary torus acts along that collar by `Skein.meridianOperator`. -/
theorem collarAction_tubeCollar_eq_meridianOperator (T : Knot.Tube K)
    (h : IsCollarOfEnd Surface.torusOrientation o (tubeCollar T)) :
    collarAction h R A (torusThreaded R A (1, 0)) = meridianOperator K o R A :=
  isMeridianOperator_iff.1 (isMeridianOperator_collarAction h R A)

/-- **The meridian acts by adding a circle around the knot.**  The class of every framed link of
the complement goes, under the action of the meridian, to the class of a framed link with one
component more, its union with a meridian band of a tube that it misses; in particular the class
of the empty link goes to the class of a meridian. -/
theorem exists_meridianOperator_mk (L : FramedLink (𝓡 3) K.complement) :
    ∃ (T : Knot.Tube K) (L' : FramedLink (𝓡 3) K.complement),
      Subtype.val '' (L' : Set K.complement) =
        Subtype.val '' (L : Set K.complement) ∪ T 0 '' (Set.Icc (-1) 1 ×ˢ sphere (0 : ℂ) 1) ∧
      L'.numComponentsB = L.numComponentsB + 1 ∧
      meridianOperator K o R A (SkeinModule.mk o R A L) = SkeinModule.mk o R A L' := by
  obtain ⟨T, L', -, hL', hn, he⟩ :=
    exists_apply_mk (isMeridianOperator_meridianOperator o R A) L
  exact ⟨T, L', hL', hn, he⟩

/-- The band of a meridian may be taken of any half-width below `π`, and around any tube missed
by the link: the classes so obtained agree. -/
theorem mk_eq_mk_of_isMeridianOperator {μ : Module.End R (SkeinModule o R A)}
    (h : IsMeridianOperator K o A μ) {T T' : Knot.Tube K} {δ δ' : ℝ}
    {L L₁ L₂ : FramedLink (𝓡 3) K.complement} (hδ : 0 < δ) (hδπ : δ < Real.pi) (hδ' : 0 < δ')
    (hδπ' : δ' < Real.pi) (hT : Disjoint (Subtype.val '' (L : Set K.complement)) T.closedTube)
    (hT' : Disjoint (Subtype.val '' (L : Set K.complement)) T'.closedTube)
    (h₁ : Subtype.val '' (L₁ : Set K.complement) =
      Subtype.val '' (L : Set K.complement) ∪ T 0 '' (Set.Icc (-δ) δ ×ˢ sphere (0 : ℂ) 1))
    (h₂ : Subtype.val '' (L₂ : Set K.complement) =
      Subtype.val '' (L : Set K.complement) ∪ T' 0 '' (Set.Icc (-δ') δ' ×ˢ sphere (0 : ℂ) 1)) :
    SkeinModule.mk o R A L₁ = SkeinModule.mk o R A L₂ := by
  rw [← h T δ L L₁ hδ hδπ hT h₁, ← h T' δ' L L₂ hδ' hδπ' hT' h₂]

section Laurent

variable {o : Manifold.Orientation (𝓡 3) K.complement}
  {μ : Module.End (LaurentPolynomial ℂ)
    (SkeinModule o (LaurentPolynomial ℂ) (isUnit_T (R := ℂ) 1).unit)}

/-- Over `ℂ[t^{±1}]` the operator that adds a meridian moves the class of every framed link: a
link and its union with a meridian have different numbers of components, which the skein module
tells apart. -/
theorem apply_mk_ne (h : IsMeridianOperator K o (isUnit_T (R := ℂ) 1).unit μ)
    (L : FramedLink (𝓡 3) K.complement) :
    μ (SkeinModule.mk o (LaurentPolynomial ℂ) (isUnit_T (R := ℂ) 1).unit L) ≠
      SkeinModule.mk o (LaurentPolynomial ℂ) (isUnit_T (R := ℂ) 1).unit L := by
  obtain ⟨T, L', -, -, hn, hμ⟩ := exists_apply_mk h L
  rw [hμ]
  exact SkeinModule.mk_ne_mk_laurent o _ rfl (by omega)

/-- Over `ℂ[t^{±1}]` the operator that adds a meridian kills the class of no framed link. -/
theorem apply_mk_ne_zero (h : IsMeridianOperator K o (isUnit_T (R := ℂ) 1).unit μ)
    (L : FramedLink (𝓡 3) K.complement) :
    μ (SkeinModule.mk o (LaurentPolynomial ℂ) (isUnit_T (R := ℂ) 1).unit L) ≠ 0 := by
  obtain ⟨T, L', -, -, -, hμ⟩ := exists_apply_mk h L
  rw [hμ]
  exact SkeinModule.mk_ne_zero_laurent o _ rfl L'

/-- The identity does not add a meridian. -/
theorem not_isMeridianOperator_id (o : Manifold.Orientation (𝓡 3) K.complement) :
    ¬ IsMeridianOperator K o (isUnit_T (R := ℂ) 1).unit LinearMap.id := fun h =>
  apply_mk_ne h ∅ rfl

/-- The zero endomorphism does not add a meridian. -/
theorem not_isMeridianOperator_zero (o : Manifold.Orientation (𝓡 3) K.complement) :
    ¬ IsMeridianOperator K o (isUnit_T (R := ℂ) 1).unit 0 := fun h =>
  apply_mk_ne_zero h ∅ rfl

/-- In the module over `ℂ[t^{±1}][x]` defined by the operator that adds a meridian, the variable
`x` sends the class of a framed link to the class of its union with a meridian, a framed link
with one component more. -/
theorem exists_X_smul_of_mk (h : IsMeridianOperator K o (isUnit_T (R := ℂ) 1).unit μ)
    (L : FramedLink (𝓡 3) K.complement) :
    ∃ L' : FramedLink (𝓡 3) K.complement, L'.numComponentsB = L.numComponentsB + 1 ∧
      (Polynomial.X : Polynomial (LaurentPolynomial ℂ)) • Module.AEval'.of μ
        (SkeinModule.mk o (LaurentPolynomial ℂ) (isUnit_T (R := ℂ) 1).unit L) =
      Module.AEval'.of μ
        (SkeinModule.mk o (LaurentPolynomial ℂ) (isUnit_T (R := ℂ) 1).unit L') := by
  obtain ⟨T, L', -, -, hn, hμ⟩ := exists_apply_mk h L
  exact ⟨L', hn, by rw [Module.AEval'.X_smul_of, hμ]⟩

/-- For a given orientation of the complement the finiteness of the localized skein module does
not depend on a choice of the operator that adds a meridian: if one such operator gives a
finitely generated localized module, so does every such operator. -/
theorem isLocalizedFinite_of_isMeridianOperator
    (h : IsMeridianOperator K o (isUnit_T (R := ℂ) 1).unit μ)
    (h' : ∃ μ', IsMeridianOperator K o (isUnit_T (R := ℂ) 1).unit μ' ∧
      IsLocalizedFinite (Module.AEval' μ')) : IsLocalizedFinite (Module.AEval' μ) := by
  obtain ⟨μ', hμ', hfin⟩ := h'
  rw [isMeridianOperator_unique h hμ']
  exact hfin

/-- The finiteness of the localized skein module does not depend on the orientation of the
complement: for the operators `μ` and `μ'` that add a meridian on the skein modules of two
orientations, the module defined by `μ` is finitely generated after localization if and only if
the module defined by `μ'` is. -/
theorem isLocalizedFinite_iff_of_orientation {o o' : Manifold.Orientation (𝓡 3) K.complement}
    {μ : Module.End (LaurentPolynomial ℂ)
      (SkeinModule o (LaurentPolynomial ℂ) (isUnit_T (R := ℂ) 1).unit)}
    {μ' : Module.End (LaurentPolynomial ℂ)
      (SkeinModule o' (LaurentPolynomial ℂ) (isUnit_T (R := ℂ) 1).unit)}
    (h : IsMeridianOperator K o (isUnit_T (R := ℂ) 1).unit μ)
    (h' : IsMeridianOperator K o' (isUnit_T (R := ℂ) 1).unit μ') :
    IsLocalizedFinite (Module.AEval' μ) ↔ IsLocalizedFinite (Module.AEval' μ') := by
  rw [LocalizedModuleSanity.isLocalizedFinite_aeval_iff,
    LocalizedModuleSanity.isLocalizedFinite_aeval_iff]
  exact ⟨h.exists_finset_aeval_of_orientation h', h'.exists_finset_aeval_of_orientation h⟩

/-- **The orientation of the sphere is no choice.**  The definition takes the skein module for
the orientation that the complement has as a part of the 3-sphere.  For any orientation `o` of
the complement, in particular for the opposite one, and the operator `μ` that adds a meridian on
its skein module, the knot has a finitely generated localized skein module if and only if the
module defined by `μ` is finitely generated after localization. -/
theorem hasFiniteLocalizedSkeinModule_iff_of_isMeridianOperator
    (h : IsMeridianOperator K o (isUnit_T (R := ℂ) 1).unit μ) :
    HasFiniteLocalizedSkeinModule K ↔ IsLocalizedFinite (Module.AEval' μ) :=
  isLocalizedFinite_iff_of_orientation (isMeridianOperator_meridianOperator _ _ _) h

/-- **The condition in terms of the skein module alone.**  For any orientation of the complement
and the operator `μ` that adds a meridian, the knot has a finitely generated localized skein
module if and only if there are finitely many elements `x₁, …, xₖ` of the skein module such that
every element `y` satisfies a relation `p(μ) y = c₁(μ) x₁ + ⋯ + cₖ(μ) xₖ` with polynomials `p`,
`cᵢ` over `ℂ[t^{±1}]`, where `p` does not vanish identically at `t = -1`. -/
theorem hasFiniteLocalizedSkeinModule_iff_exists_finset
    (h : IsMeridianOperator K o (isUnit_T (R := ℂ) 1).unit μ) :
    HasFiniteLocalizedSkeinModule K ↔
      ∃ s : Finset (SkeinModule o (LaurentPolynomial ℂ) (isUnit_T (R := ℂ) 1).unit),
        ∀ y, ∃ p : Polynomial (LaurentPolynomial ℂ), p.map evalNegOne ≠ 0 ∧
          ∃ c : SkeinModule o (LaurentPolynomial ℂ) (isUnit_T (R := ℂ) 1).unit →
              Polynomial (LaurentPolynomial ℂ),
            Polynomial.aeval μ p y = ∑ x ∈ s, Polynomial.aeval μ (c x) x :=
  (hasFiniteLocalizedSkeinModule_iff_of_isMeridianOperator h).trans
    (LocalizedModuleSanity.isLocalizedFinite_aeval_iff μ)

/-- **Neither the orientation nor the operator is a choice.**  For every orientation of the
complement of a knot exactly one endomorphism of the skein module over `ℂ[t^{±1}]` adds a
meridian; and the knot has a finitely generated localized skein module if and only if, for every
orientation of its complement, this operator defines a module that is finitely generated after
localization. -/
theorem existsUnique_isMeridianOperator_and_hasFiniteLocalizedSkeinModule_iff
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    (∀ o : Manifold.Orientation (𝓡 3) K.complement,
      ∃! μ : Module.End (LaurentPolynomial ℂ)
          (SkeinModule o (LaurentPolynomial ℂ) (isUnit_T (R := ℂ) 1).unit),
        IsMeridianOperator K o (isUnit_T (R := ℂ) 1).unit μ) ∧
    (HasFiniteLocalizedSkeinModule K ↔
      ∀ (o : Manifold.Orientation (𝓡 3) K.complement)
        (μ : Module.End (LaurentPolynomial ℂ)
          (SkeinModule o (LaurentPolynomial ℂ) (isUnit_T (R := ℂ) 1).unit)),
        IsMeridianOperator K o (isUnit_T (R := ℂ) 1).unit μ →
          IsLocalizedFinite (Module.AEval' μ)) := by
  refine ⟨fun o => existsUnique_isMeridianOperator K o _,
    fun h o μ hμ => (hasFiniteLocalizedSkeinModule_iff_of_isMeridianOperator hμ).1 h,
    fun h => ?_⟩
  exact h _ _ (isMeridianOperator_meridianOperator _ _ _)

/-- A knot whose complement has a skein module finitely generated over `ℂ[t^{±1}][x]`, the
variable `x` adding a meridian, has a finitely generated localized skein module.  This is the
case of the two-bridge knots, whose skein module is free of finite rank over `ℂ[t^{±1}][x]`. -/
theorem hasFiniteLocalizedSkeinModule_of_finite
    (h : IsMeridianOperator K o (isUnit_T (R := ℂ) 1).unit μ)
    [Module.Finite (Polynomial (LaurentPolynomial ℂ)) (Module.AEval' μ)] :
    HasFiniteLocalizedSkeinModule K :=
  (hasFiniteLocalizedSkeinModule_iff_of_isMeridianOperator h).2
    (LocalizedModuleSanity.isLocalizedFinite_of_finite _)

/-- A knot with a finitely generated localized skein module has, on the skein module of its
complement oriented as a part of the 3-sphere, an operator that adds a meridian; this operator
is the only one, it is neither the identity nor zero, and the module it defines is finitely
generated after localization. -/
theorem exists_unique_of_hasFiniteLocalizedSkeinModule (h : HasFiniteLocalizedSkeinModule K) :
    ∃ μ : Module.End (LaurentPolynomial ℂ)
        (SkeinModule ((Manifold.sphereOrientation 3).restrictOpens K.complement)
          (LaurentPolynomial ℂ) (isUnit_T (R := ℂ) 1).unit),
      IsMeridianOperator K ((Manifold.sphereOrientation 3).restrictOpens K.complement)
        (isUnit_T (R := ℂ) 1).unit μ ∧
      (∀ μ', IsMeridianOperator K ((Manifold.sphereOrientation 3).restrictOpens K.complement)
        (isUnit_T (R := ℂ) 1).unit μ' → μ' = μ) ∧
      μ ≠ LinearMap.id ∧ μ ≠ 0 ∧ IsLocalizedFinite (Module.AEval' μ) := by
  obtain ⟨μ, hμ, hfin⟩ : ∃ μ, IsMeridianOperator K
      ((Manifold.sphereOrientation 3).restrictOpens K.complement) (isUnit_T (R := ℂ) 1).unit μ ∧
      IsLocalizedFinite (Module.AEval' μ) :=
    ⟨_, isMeridianOperator_meridianOperator _ _ _, h⟩
  refine ⟨μ, hμ, fun μ' hμ' => isMeridianOperator_unique hμ' hμ, ?_, ?_, hfin⟩
  · rintro rfl
    exact not_isMeridianOperator_id _ hμ
  · rintro rfl
    exact not_isMeridianOperator_zero _ hμ

open scoped TensorProduct

/-- The operator that adds a meridian is no choice: a knot has a finitely generated localized
skein module if and only if every operator that adds a meridian, on the skein module of the
complement oriented as a part of the 3-sphere, defines a module that is finitely generated after
localization. -/
theorem hasFiniteLocalizedSkeinModule_iff_forall :
    HasFiniteLocalizedSkeinModule K ↔
      ∀ μ : Module.End (LaurentPolynomial ℂ)
          (SkeinModule ((Manifold.sphereOrientation 3).restrictOpens K.complement)
            (LaurentPolynomial ℂ) (isUnit_T (R := ℂ) 1).unit),
        IsMeridianOperator K ((Manifold.sphereOrientation 3).restrictOpens K.complement)
          (isUnit_T (R := ℂ) 1).unit μ → IsLocalizedFinite (Module.AEval' μ) := by
  constructor
  · exact fun h μ hμ => (hasFiniteLocalizedSkeinModule_iff_of_isMeridianOperator hμ).1 h
  · exact fun h => h _ (isMeridianOperator_meridianOperator _ _ _)

/-- A module over a ring `R` with an endomorphism `φ`, spanned over `R` by the images of finitely
many elements under the powers of `φ`, is finitely generated over `R[x]`, the variable acting by
`φ`. -/
theorem finite_aeval_of_span_pow {R S : Type*} [CommRing R] [AddCommGroup S] [Module R S]
    (φ : Module.End R S) (s : Finset S)
    (hs : Submodule.span R {x | ∃ y ∈ s, ∃ j : ℕ, (φ ^ j) y = x} = ⊤) :
    Module.Finite (Polynomial R) (Module.AEval' φ) := by
  classical
  have key : ∀ x ∈ Submodule.span R {x | ∃ y ∈ s, ∃ j : ℕ, (φ ^ j) y = x},
      Module.AEval'.of φ x ∈ Submodule.span (Polynomial R)
        ((s.image (Module.AEval'.of φ) : Finset (Module.AEval' φ)) : Set (Module.AEval' φ)) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y, hy, j, rfl⟩ := hx
      have h1 : Module.AEval'.of φ ((φ ^ j) y) =
          (Polynomial.X ^ j : Polynomial R) • Module.AEval'.of φ y :=
        (Module.AEval'.X_pow_smul_of φ y j).symm
      rw [h1]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      rw [Finset.coe_image]
      exact ⟨y, hy, rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul r x _ hx =>
      have h2 : Module.AEval'.of φ (r • x) = (Polynomial.C r : Polynomial R) •
          Module.AEval'.of φ x := by
        rw [Module.AEval.C_smul, map_smul]
      rw [h2]
      exact Submodule.smul_mem _ _ hx
  refine ⟨⟨s.image (Module.AEval'.of φ), eq_top_iff.mpr fun m _ => ?_⟩⟩
  obtain ⟨x, rfl⟩ := (Module.AEval'.of φ).surjective m
  exact key x (by rw [hs]; exact Submodule.mem_top)

/-- A knot whose complement has a skein module spanned over `ℂ[t^{±1}]` by the classes of
finitely many framed links with any number of meridians added has a finitely generated
localized skein module.  This is how the two-bridge knots have one: there the classes of
finitely many links, with meridians added, form a basis. -/
theorem hasFiniteLocalizedSkeinModule_of_span_pow
    (h : IsMeridianOperator K o (isUnit_T (R := ℂ) 1).unit μ)
    (s : Finset (FramedLink (𝓡 3) K.complement))
    (hs : Submodule.span (LaurentPolynomial ℂ) {x | ∃ L ∈ s, ∃ j : ℕ,
      (μ ^ j) (SkeinModule.mk o (LaurentPolynomial ℂ) (isUnit_T (R := ℂ) 1).unit L) = x} = ⊤) :
    HasFiniteLocalizedSkeinModule K := by
  classical
  have hfin : Module.Finite (Polynomial (LaurentPolynomial ℂ)) (Module.AEval' μ) := by
    refine finite_aeval_of_span_pow μ
      (s.image (SkeinModule.mk o (LaurentPolynomial ℂ) (isUnit_T (R := ℂ) 1).unit)) ?_
    rw [← hs]
    congr 1
    ext x
    constructor
    · rintro ⟨y, hy, j, rfl⟩
      obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hy
      exact ⟨L, hL, j, rfl⟩
    · rintro ⟨L, hL, j, rfl⟩
      exact ⟨_, Finset.mem_image_of_mem _ hL, j, rfl⟩
  exact hasFiniteLocalizedSkeinModule_of_finite h

/-- A knot whose complement has a skein module spanned over `ℂ[t^{±1}]` by the empty link with
any number of meridians added has a finitely generated localized skein module.  This is the
shape of the trivial knot, whose complement is a solid torus with the meridian as its core. -/
theorem hasFiniteLocalizedSkeinModule_of_span_pow_empty
    (h : IsMeridianOperator K o (isUnit_T (R := ℂ) 1).unit μ)
    (hs : Submodule.span (LaurentPolynomial ℂ) (Set.range fun j : ℕ =>
      (μ ^ j) (SkeinModule.mk o (LaurentPolynomial ℂ) (isUnit_T (R := ℂ) 1).unit ∅)) = ⊤) :
    HasFiniteLocalizedSkeinModule K := by
  refine hasFiniteLocalizedSkeinModule_of_span_pow h {∅} ?_
  rw [← hs]
  congr 1
  ext x
  simp

/-- A knot whose complement has a skein module that is finitely generated over `ℂ[t^{±1}]`
alone, and an operator that adds a meridian, has a finitely generated localized skein module. -/
theorem hasFiniteLocalizedSkeinModule_of_finite_laurent
    (h : IsMeridianOperator K o (isUnit_T (R := ℂ) 1).unit μ)
    [Module.Finite (LaurentPolynomial ℂ)
      (SkeinModule o (LaurentPolynomial ℂ) (isUnit_T (R := ℂ) 1).unit)] :
    HasFiniteLocalizedSkeinModule K :=
  hasFiniteLocalizedSkeinModule_of_finite h

/-- The `R`-span of a family in a module with an endomorphism `φ` lies in its span over `R[x]`,
the variable acting by `φ`. -/
theorem span_range_of_mem {R S ι : Type*} [CommRing R] [AddCommGroup S] [Module R S]
    (φ : Module.End R S) (g : ι → S) (x : S) (hx : x ∈ Submodule.span R (Set.range g)) :
    Module.AEval'.of φ x ∈ Submodule.span (Polynomial R)
      (Set.range fun i => Module.AEval'.of φ (g i)) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact Submodule.subset_span ⟨i, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx =>
    have h2 : Module.AEval'.of φ (r • x) = (Polynomial.C r : Polynomial R) •
        Module.AEval'.of φ x := by
      rw [Module.AEval.C_smul, map_smul]
    rw [h2]
    exact Submodule.smul_mem _ _ hx

/-- If the elements `g i` span a module `M` over `A` and the base change `B ⊗ M` is finitely
generated over `B`, then finitely many of the elements `1 ⊗ g i` generate it. -/
theorem exists_finset_span_one_tmul_eq_top {A B M ι : Type*} [CommRing A] [CommRing B]
    [Algebra A B] [AddCommGroup M] [Module A M] (g : ι → M)
    (hg : Submodule.span A (Set.range g) = ⊤) [Module.Finite B (TensorProduct A B M)] :
    ∃ s : Finset ι, Submodule.span B
      ((fun i => (1 : B) ⊗ₜ[A] g i) '' (s : Set ι)) = ⊤ := by
  classical
  have h1 : Submodule.span B ((fun i => (1 : B) ⊗ₜ[A] g i) '' Set.univ) = ⊤ := by
    have h := Submodule.baseChange_span (R := A) B (Set.range g)
    rw [hg, Submodule.baseChange_top] at h
    rw [h]
    congr 1
    ext x
    simp
  have h2 : (Submodule.span B ((fun i => (1 : B) ⊗ₜ[A] g i) '' Set.univ)).FG := by
    rw [h1]
    exact Module.Finite.fg_top
  obtain ⟨s', hs', hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp h2
  obtain ⟨s, -, rfl⟩ := Finset.subset_set_image_iff.mp hs'
  refine ⟨s, ?_⟩
  rw [← h1, hspan, Finset.coe_image]

/-- If the localization `D̄ ⊗ S` of the skein module `S` of the complement, for an endomorphism
`μ` of `S`, is finitely generated, then finitely many classes of framed links generate it. -/
theorem exists_finset_span_of_isLocalizedFinite (o : Manifold.Orientation (𝓡 3) K.complement)
    (μ : Module.End (LaurentPolynomial ℂ)
      (SkeinModule o (LaurentPolynomial ℂ) (isUnit_T (R := ℂ) 1).unit))
    (hfin : IsLocalizedFinite (Module.AEval' μ)) :
    ∃ s : Finset (FramedLink (𝓡 3) K.complement),
      letI : Algebra (Polynomial (LaurentPolynomial ℂ)) LocalCoefficientRing :=
        meridianHom.toAlgebra
      Submodule.span LocalCoefficientRing
        ((fun L : FramedLink (𝓡 3) K.complement =>
          (1 : LocalCoefficientRing) ⊗ₜ[Polynomial (LaurentPolynomial ℂ)] Module.AEval'.of μ
            (SkeinModule.mk o (LaurentPolynomial ℂ) (isUnit_T (R := ℂ) 1).unit L)) ''
          (s : Set (FramedLink (𝓡 3) K.complement))) = ⊤ := by
  let _ : Algebra (Polynomial (LaurentPolynomial ℂ)) LocalCoefficientRing := meridianHom.toAlgebra
  have hfin' : Module.Finite LocalCoefficientRing
      (TensorProduct (Polynomial (LaurentPolynomial ℂ)) LocalCoefficientRing (Module.AEval' μ)) :=
    hfin
  have hspan : Submodule.span (Polynomial (LaurentPolynomial ℂ))
      (Set.range fun L : FramedLink (𝓡 3) K.complement => Module.AEval'.of μ
        (SkeinModule.mk o (LaurentPolynomial ℂ) (isUnit_T (R := ℂ) 1).unit L)) = ⊤ := by
    refine eq_top_iff.mpr fun m _ => ?_
    obtain ⟨x, rfl⟩ := (Module.AEval'.of μ).surjective m
    have hx : x ∈ Submodule.span (LaurentPolynomial ℂ)
        (Set.range (SkeinModule.mk o (LaurentPolynomial ℂ) (isUnit_T (R := ℂ) 1).unit)) := by
      rw [SkeinModule.span_range_mk]; exact Submodule.mem_top
    exact span_range_of_mem μ _ x hx
  exact exists_finset_span_one_tmul_eq_top (B := LocalCoefficientRing) _ hspan

-- Unifying the skein module of the sphere-oriented complement is slow.
set_option maxHeartbeats 400000 in
/-- **Finitely many framed links generate the localized skein module.**  If the localized skein
module of the complement of `K` is finitely generated, there are finitely many framed links in
the complement whose classes generate the localized skein module `D̄ ⊗ S` over the local ring
`D̄`: the classes of the framed links span the skein module, so finitely many of them
suffice. -/
theorem exists_finset_span_of_hasFiniteLocalizedSkeinModule (h : HasFiniteLocalizedSkeinModule K) :
    ∃ (μ : Module.End (LaurentPolynomial ℂ)
        (SkeinModule ((Manifold.sphereOrientation 3).restrictOpens K.complement)
          (LaurentPolynomial ℂ) (isUnit_T (R := ℂ) 1).unit))
      (s : Finset (FramedLink (𝓡 3) K.complement)),
      IsMeridianOperator K ((Manifold.sphereOrientation 3).restrictOpens K.complement)
        (isUnit_T (R := ℂ) 1).unit μ ∧
      letI : Algebra (Polynomial (LaurentPolynomial ℂ)) LocalCoefficientRing :=
        meridianHom.toAlgebra
      Submodule.span LocalCoefficientRing
        ((fun L : FramedLink (𝓡 3) K.complement =>
          (1 : LocalCoefficientRing) ⊗ₜ[Polynomial (LaurentPolynomial ℂ)] Module.AEval'.of μ
            (SkeinModule.mk ((Manifold.sphereOrientation 3).restrictOpens K.complement)
              (LaurentPolynomial ℂ) (isUnit_T (R := ℂ) 1).unit L)) ''
          (s : Set (FramedLink (𝓡 3) K.complement))) = ⊤ := by
  have key : ∀ {μ}, IsMeridianOperator K
      ((Manifold.sphereOrientation 3).restrictOpens K.complement) (isUnit_T (R := ℂ) 1).unit μ →
      IsLocalizedFinite (Module.AEval' μ) := fun hμ =>
    (hasFiniteLocalizedSkeinModule_iff_of_isMeridianOperator hμ).1 h
  obtain ⟨μ, hμ⟩ := exists_isMeridianOperator K
      ((Manifold.sphereOrientation 3).restrictOpens K.complement) (isUnit_T (R := ℂ) 1).unit
  obtain ⟨s, hs⟩ := exists_finset_span_of_isLocalizedFinite _ μ (key hμ)
  exact ⟨μ, s, hμ, hs⟩

end Laurent

section GreatCircle

open Knot.SphereTube (greatCircle)
open scoped TensorProduct

/-- The classes of the empty link with meridians added are carried to one another by an
identification of two skein modules of the complement which fixes the classes of framed
links. -/
theorem apply_pow_mk_empty_of_linearEquiv {o o' : Manifold.Orientation (𝓡 3) K.complement}
    {A A' : Rˣ} {μ : Module.End R (SkeinModule o R A)} {μ' : Module.End R (SkeinModule o' R A')}
    (h : IsMeridianOperator K o A μ) (h' : IsMeridianOperator K o' A' μ')
    (Φ : SkeinModule o R A ≃ₗ[R] SkeinModule o' R A')
    (hΦ : ∀ L, Φ (SkeinModule.mk o R A L) = SkeinModule.mk o' R A' L) (j : ℕ) :
    Φ ((μ ^ j) (SkeinModule.mk o R A ∅)) = (μ' ^ j) (SkeinModule.mk o' R A' ∅) := by
  induction j with
  | zero => simpa using hΦ ∅
  | succ j ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih]
    exact h.map_apply h' Φ.toLinearMap hΦ _

/-- **The skein module of the complement of the trivial knot is free on the powers of the
meridian.**  The complement of the great circle `t ↦ (e^{it}, 0)` of the 3-sphere is an open
solid torus, with a meridian of the circle as its core.  For every orientation of the
complement, every commutative ring and every unit `A`, the classes of the empty link with `j`
meridians added, `j ≥ 0`, form a basis of the skein module of the complement. -/
theorem exists_basis_pow_mk_empty_greatCircle
    {o : Manifold.Orientation (𝓡 3) greatCircle.complement}
    {μ : Module.End R (SkeinModule o R A)} (h : IsMeridianOperator greatCircle o A μ) :
    ∃ b : Module.Basis ℕ R (SkeinModule o R A),
      ∀ j : ℕ, b j = (μ ^ j) (SkeinModule.mk o R A ∅) := by
  rcases isCollarOfEnd_tubeCollar_or_neg (Knot.SphereTube.tube 0) o with hc | hc
  · rw [isMeridianOperator_unique h (isMeridianOperator_collarAction hc R A)]
    exact UnknotComplement.exists_basis_collarAction_pow_empty hc R A
  · obtain ⟨B, rfl⟩ : ∃ B : Rˣ, A = B⁻¹ := ⟨A⁻¹, (inv_inv A).symm⟩
    obtain ⟨b, hb⟩ := UnknotComplement.exists_basis_collarAction_pow_empty hc R B
    refine ⟨b.map (SkeinModule.negEquiv o R B), fun j => ?_⟩
    rw [Module.Basis.map_apply, hb]
    exact apply_pow_mk_empty_of_linearEquiv (isMeridianOperator_collarAction hc R B) h
      (SkeinModule.negEquiv o R B) (SkeinModule.negEquiv_mk o R B) j

/-- A module `S` over `R` with an endomorphism `φ` and an element `v` whose images under the
powers of `φ` form a basis is free of rank one over `R[x]`, the variable acting by `φ`: every
element is `p • v` for exactly one polynomial `p`. -/
theorem bijective_smul_of_of_basis_pow {R S : Type*} [CommRing R] [AddCommGroup S] [Module R S]
    (φ : Module.End R S) (v : S) (b : Module.Basis ℕ R S) (hb : ∀ j, b j = (φ ^ j) v) :
    Function.Bijective fun p : Polynomial R => p • Module.AEval'.of φ v := by
  set E : Polynomial R ≃ₗ[R] S := (Polynomial.basisMonomials R).equiv b (Equiv.refl ℕ) with hE
  have key : ∀ p : Polynomial R, p • Module.AEval'.of φ v = Module.AEval'.of φ (E p) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [add_smul, hp, hq, map_add, map_add]
    | monomial n a =>
      have h2 : (Polynomial.monomial n a : Polynomial R) = a • Polynomial.basisMonomials R n := by
        rw [Polynomial.coe_basisMonomials, Polynomial.smul_monomial, smul_eq_mul, mul_one]
      have h1 : E (Polynomial.monomial n a) = a • (φ ^ n) v := by
        rw [h2, map_smul, hE, Module.Basis.equiv_apply, Equiv.refl_apply, hb]
      rw [h1, ← Module.AEval.of_aeval_smul, Polynomial.aeval_monomial]
      simp [Algebra.algebraMap_eq_smul_one]
  have hfun : (fun p : Polynomial R => p • Module.AEval'.of φ v) = Module.AEval'.of φ ∘ E :=
    funext key
  rw [hfun]
  exact (Module.AEval'.of φ).bijective.comp E.bijective

/-- **The skein module of the complement of the trivial knot is free of rank one over the
polynomial ring of the meridian.**  For the great circle of the 3-sphere, any orientation of its
complement and the operator `μ` that adds a meridian, every element of the skein module, seen
as a module over `R[x]` with `x` acting by `μ`, is `p • [∅]` for exactly one polynomial `p`. -/
theorem bijective_smul_of_mk_empty_greatCircle
    {o : Manifold.Orientation (𝓡 3) greatCircle.complement}
    {μ : Module.End R (SkeinModule o R A)} (h : IsMeridianOperator greatCircle o A μ) :
    Function.Bijective fun p : Polynomial R =>
      p • Module.AEval'.of μ (SkeinModule.mk o R A ∅) := by
  obtain ⟨b, hb⟩ := exists_basis_pow_mk_empty_greatCircle h
  exact bijective_smul_of_of_basis_pow μ _ b hb

/-- If every element of a module `M` over `A` is `p • g` for exactly one `p`, then the base
change `B ⊗ M` is free of rank one over `B` on the image of `g`. -/
theorem exists_linearEquiv_tensor_of_bijective_smul {A B M : Type*} [CommRing A] [CommRing B]
    [Algebra A B] [AddCommGroup M] [Module A M] (g : M)
    (hg : Function.Bijective fun p : A => p • g) :
    ∃ e : B ≃ₗ[B] B ⊗[A] M, e 1 = (1 : B) ⊗ₜ[A] g := by
  let e₀ : A ≃ₗ[A] M := LinearEquiv.ofBijective (LinearMap.toSpanSingleton A M g) hg
  refine ⟨(TensorProduct.AlgebraTensorModule.rid A B B).symm ≪≫ₗ
    LinearEquiv.baseChange A B A M e₀, ?_⟩
  simp only [LinearEquiv.trans_apply, TensorProduct.AlgebraTensorModule.rid_symm_apply,
    LinearEquiv.baseChange_tmul]
  exact congrArg (fun m => (1 : B) ⊗ₜ[A] m) (one_smul A g)

/-- **The localized skein module of the trivial knot is free of rank one, generated by the
empty link.**  For the great circle of the 3-sphere, any orientation of its complement and the
operator `μ` that adds a meridian, the module `D̄ ⊗ S` over the local ring `D̄` is isomorphic to
`D̄` itself, the unit going to the class of the empty link. -/
theorem exists_linearEquiv_localized_greatCircle
    {o : Manifold.Orientation (𝓡 3) greatCircle.complement}
    {μ : Module.End (LaurentPolynomial ℂ)
      (SkeinModule o (LaurentPolynomial ℂ) (isUnit_T (R := ℂ) 1).unit)}
    (h : IsMeridianOperator greatCircle o (isUnit_T (R := ℂ) 1).unit μ) :
    letI : Algebra (Polynomial (LaurentPolynomial ℂ)) LocalCoefficientRing :=
      meridianHom.toAlgebra
    ∃ e : LocalCoefficientRing ≃ₗ[LocalCoefficientRing]
        LocalCoefficientRing ⊗[Polynomial (LaurentPolynomial ℂ)] Module.AEval' μ,
      e 1 = (1 : LocalCoefficientRing) ⊗ₜ[Polynomial (LaurentPolynomial ℂ)] Module.AEval'.of μ
        (SkeinModule.mk o (LaurentPolynomial ℂ) (isUnit_T (R := ℂ) 1).unit ∅) := by
  let _ : Algebra (Polynomial (LaurentPolynomial ℂ)) LocalCoefficientRing := meridianHom.toAlgebra
  exact exists_linearEquiv_tensor_of_bijective_smul (B := LocalCoefficientRing) _
    (bijective_smul_of_mk_empty_greatCircle h)

/-- The skein module of the complement of the great circle is spanned by the classes of the
empty link with any number of meridians added. -/
theorem span_pow_mk_empty_greatCircle {o : Manifold.Orientation (𝓡 3) greatCircle.complement}
    {μ : Module.End R (SkeinModule o R A)} (h : IsMeridianOperator greatCircle o A μ) :
    Submodule.span R (Set.range fun j : ℕ => (μ ^ j) (SkeinModule.mk o R A ∅)) = ⊤ := by
  obtain ⟨b, hb⟩ := exists_basis_pow_mk_empty_greatCircle h
  rw [← b.span_eq]
  exact congrArg _ (congrArg Set.range (funext fun j => (hb j).symm))

/-- **The trivial knot has a finitely generated localized skein module.**  The knot is the great
circle `t ↦ (e^{it}, 0)` of the 3-sphere: the skein module of its complement is spanned by the
empty link with meridians added. -/
theorem hasFiniteLocalizedSkeinModule_greatCircle :
    HasFiniteLocalizedSkeinModule greatCircle := by
  obtain ⟨μ, hμ⟩ := exists_isMeridianOperator greatCircle
    ((Manifold.sphereOrientation 3).restrictOpens greatCircle.complement)
    (isUnit_T (R := ℂ) 1).unit
  exact hasFiniteLocalizedSkeinModule_of_span_pow_empty hμ (span_pow_mk_empty_greatCircle hμ)

/-- **The unknot.**  The unknot of the 3-sphere, the image of the round circle of `ℝ³` under the
inverse stereographic projection, has a finitely generated localized skein module.  More
precisely, for every orientation of its complement and the operator `μ` that adds a meridian,
the classes of the empty link with `j` meridians added, `j ≥ 0`, form a basis of the skein
module over `ℂ[t^{±1}]`, and the localized skein module `D̄ ⊗ S` is free of rank one over the
local ring `D̄`: it is isomorphic to `D̄`, the unit going to the class of the empty link. -/
theorem hasFiniteLocalizedSkeinModule_unknot_and_exists_basis :
    HasFiniteLocalizedSkeinModule Knot.unknot.toSphere ∧
      ∀ (o : Manifold.Orientation (𝓡 3) Knot.unknot.toSphere.complement)
        (μ : Module.End (LaurentPolynomial ℂ)
          (SkeinModule o (LaurentPolynomial ℂ) (isUnit_T (R := ℂ) 1).unit)),
        IsMeridianOperator Knot.unknot.toSphere o (isUnit_T (R := ℂ) 1).unit μ →
          (∃ b : Module.Basis ℕ (LaurentPolynomial ℂ)
              (SkeinModule o (LaurentPolynomial ℂ) (isUnit_T (R := ℂ) 1).unit),
            ∀ j : ℕ, b j =
              (μ ^ j) (SkeinModule.mk o (LaurentPolynomial ℂ) (isUnit_T (R := ℂ) 1).unit ∅)) ∧
          letI : Algebra (Polynomial (LaurentPolynomial ℂ)) LocalCoefficientRing :=
            meridianHom.toAlgebra
          ∃ e : LocalCoefficientRing ≃ₗ[LocalCoefficientRing]
              LocalCoefficientRing ⊗[Polynomial (LaurentPolynomial ℂ)] Module.AEval' μ,
            e 1 = (1 : LocalCoefficientRing) ⊗ₜ[Polynomial (LaurentPolynomial ℂ)]
              Module.AEval'.of μ
                (SkeinModule.mk o (LaurentPolynomial ℂ) (isUnit_T (R := ℂ) 1).unit ∅) := by
  rw [← Knot.SphereTube.greatCircle_eq_unknot_toSphere]
  exact ⟨hasFiniteLocalizedSkeinModule_greatCircle, fun o μ h =>
    ⟨exists_basis_pow_mk_empty_greatCircle h, exists_linearEquiv_localized_greatCircle h⟩⟩

/-- **The localization matters for the trivial knot.**  The unknot has a finitely generated
localized skein module, although the skein module of its complement is not finitely generated
over `ℂ[t^{±1}]`, for any orientation: it is free of infinite rank, on the empty link with
meridians added.  The condition bears on the extension to the local ring `D̄` of the module over
`ℂ[t^{±1}][x]` in which `x` adds a meridian, not on the skein module over its ground ring. -/
theorem hasFiniteLocalizedSkeinModule_unknot_and_not_finite :
    HasFiniteLocalizedSkeinModule Knot.unknot.toSphere ∧
      ∀ o : Manifold.Orientation (𝓡 3) Knot.unknot.toSphere.complement,
        ¬ Module.Finite (LaurentPolynomial ℂ)
          (SkeinModule o (LaurentPolynomial ℂ) (isUnit_T (R := ℂ) 1).unit) := by
  refine ⟨hasFiniteLocalizedSkeinModule_unknot_and_exists_basis.1, fun o hfin => ?_⟩
  obtain ⟨μ, hμ⟩ := exists_isMeridianOperator Knot.unknot.toSphere o (isUnit_T (R := ℂ) 1).unit
  obtain ⟨b, -⟩ := (hasFiniteLocalizedSkeinModule_unknot_and_exists_basis.2 o μ hμ).1
  have : Finite ℕ := Module.Finite.finite_basis b
  exact not_finite ℕ

/-- **The unknot and the action of its meridian.**  The unknot has a finitely generated localized
skein module, and on its complement the operator whose localization the condition measures sends
the class of every framed link to the class of its union with one meridian band. -/
theorem hasFiniteLocalizedSkeinModule_unknot_and_meridianOperator_mk :
    HasFiniteLocalizedSkeinModule Knot.unknot.toSphere ∧
      ∀ {o : Manifold.Orientation (𝓡 3) Knot.unknot.toSphere.complement} {R : Type} [CommRing R]
        {A : Rˣ} (L : FramedLink (𝓡 3) Knot.unknot.toSphere.complement),
      ∃ (T : Knot.Tube Knot.unknot.toSphere)
        (L' : FramedLink (𝓡 3) Knot.unknot.toSphere.complement),
        Subtype.val '' (L' : Set Knot.unknot.toSphere.complement) =
          Subtype.val '' (L : Set Knot.unknot.toSphere.complement) ∪
            T 0 '' (Set.Icc (-1) 1 ×ˢ sphere (0 : ℂ) 1) ∧
        L'.numComponentsB = L.numComponentsB + 1 ∧
        meridianOperator Knot.unknot.toSphere o R A (SkeinModule.mk o R A L) =
          SkeinModule.mk o R A L' :=
  ⟨hasFiniteLocalizedSkeinModule_unknot_and_exists_basis.1, fun L => exists_meridianOperator_mk L⟩

/-- **For a free skein module the rank decides.**  Let the skein module of the complement of a
knot, as a module over `ℂ[t^{±1}][x]` with `x` adding a meridian, be free on a family indexed by
`ι`, as it is for the trivial knot with the empty link for only generator.  Then the knot has a
finitely generated localized skein module if and only if `ι` is finite: the localized module is
free on the same family over the local ring `D̄`.  So a knot whose skein module were free of
infinite rank over the polynomial ring of the meridian would fail the condition. -/
theorem hasFiniteLocalizedSkeinModule_iff_finite_of_basis {ι : Type*}
    {μ : Module.End (LaurentPolynomial ℂ)
      (SkeinModule o (LaurentPolynomial ℂ) (isUnit_T (R := ℂ) 1).unit)}
    (h : IsMeridianOperator K o (isUnit_T (R := ℂ) 1).unit μ)
    (b : Module.Basis ι (Polynomial (LaurentPolynomial ℂ)) (Module.AEval' μ)) :
    HasFiniteLocalizedSkeinModule K ↔ Finite ι := by
  rw [hasFiniteLocalizedSkeinModule_iff_of_isMeridianOperator h]
  constructor
  · intro hfin
    let _ : Algebra (Polynomial (LaurentPolynomial ℂ)) LocalCoefficientRing :=
      meridianHom.toAlgebra
    have h' : Module.Finite LocalCoefficientRing
        (LocalCoefficientRing ⊗[Polynomial (LaurentPolynomial ℂ)] Module.AEval' μ) := hfin
    exact Module.Finite.finite_basis (Algebra.TensorProduct.basis LocalCoefficientRing b)
  · intro hι
    have : Module.Finite (Polynomial (LaurentPolynomial ℂ)) (Module.AEval' μ) :=
      Module.Finite.of_basis b
    exact LocalizedModuleSanity.isLocalizedFinite_of_finite _

/-- **A failure criterion.**  A knot whose skein module, as a module over `ℂ[t^{±1}][x]` with `x`
adding a meridian, is free on an infinite family does not have a finitely generated localized
skein module, whatever the orientation of the complement used for the skein module. -/
theorem not_hasFiniteLocalizedSkeinModule_of_basis_of_infinite {ι : Type*} [Infinite ι]
    {μ : Module.End (LaurentPolynomial ℂ)
      (SkeinModule o (LaurentPolynomial ℂ) (isUnit_T (R := ℂ) 1).unit)}
    (h : IsMeridianOperator K o (isUnit_T (R := ℂ) 1).unit μ)
    (b : Module.Basis ι (Polynomial (LaurentPolynomial ℂ)) (Module.AEval' μ)) :
    ¬ HasFiniteLocalizedSkeinModule K := fun hK =>
  have : Finite ι := (hasFiniteLocalizedSkeinModule_iff_finite_of_basis h b).1 hK
  not_finite ι

end GreatCircle

section Conventions

open scoped TensorProduct

/-- A module over `ℂ[t^{±1}]` with an operator `φ` which is finitely generated after
localization, the variable `x` acting by `φ`, is also finitely generated after localization when
`x` acts by `-φ`: substitute `-x` for `x` in the polynomials of the criterion. -/
theorem isLocalizedFinite_aeval_neg {N : Type*} [AddCommGroup N] [Module (LaurentPolynomial ℂ) N]
    (φ : Module.End (LaurentPolynomial ℂ) N) (h : IsLocalizedFinite (Module.AEval' φ)) :
    IsLocalizedFinite (Module.AEval' (-φ)) := by
  rw [LocalizedModuleSanity.isLocalizedFinite_aeval_iff] at h ⊢
  obtain ⟨s, hs⟩ := h
  have key : ∀ p : Polynomial (LaurentPolynomial ℂ),
      Polynomial.aeval (-φ) (p.comp (-Polynomial.X)) = Polynomial.aeval φ p := by
    intro p
    rw [Polynomial.aeval_comp]
    simp
  refine ⟨s, fun y => ?_⟩
  obtain ⟨p, hp, c, hc⟩ := hs y
  refine ⟨p.comp (-Polynomial.X), ?_, fun x => (c x).comp (-Polynomial.X), ?_⟩
  · rw [Polynomial.map_comp, Polynomial.map_neg, Polynomial.map_X, Ne,
      Polynomial.comp_neg_X_eq_zero_iff]
    exact hp
  · simp only [key]
    exact hc

/-- **The sign of the meridian is no choice.**  The source sends the meridian to `-(M + M⁻¹)`.
With the other sign, that is with the variable `x` acting by `-μ` in place of the operator `μ`
that adds a meridian, so that `μ` goes to `M + M⁻¹`, the same knots have a finitely generated
localized skein module. -/
theorem hasFiniteLocalizedSkeinModule_iff_neg
    {μ : Module.End (LaurentPolynomial ℂ)
      (SkeinModule o (LaurentPolynomial ℂ) (isUnit_T (R := ℂ) 1).unit)}
    (h : IsMeridianOperator K o (isUnit_T (R := ℂ) 1).unit μ) :
    HasFiniteLocalizedSkeinModule K ↔ IsLocalizedFinite (Module.AEval' (-μ)) :=
  (hasFiniteLocalizedSkeinModule_iff_of_isMeridianOperator h).trans
    ⟨isLocalizedFinite_aeval_neg μ, fun h' => neg_neg μ ▸ isLocalizedFinite_aeval_neg (-μ) h'⟩

/-- **The local ring is a discrete valuation ring, flat over the polynomial ring of the
meridian.**  The local ring `D̄` is a discrete valuation ring with uniformizer `1 + t`, and it is
flat over `ℂ[t^{±1}][x]`, the variable `x` going to `-(M + M⁻¹)`.  So, for the operator `μ` that
adds a meridian, the knot has a finitely generated localized skein module if and only if its
localized skein module is a direct sum of finitely many copies of `D̄` and of finitely many
quotients of `D̄` by powers of `1 + t`. -/
theorem isDiscreteValuationRing_and_hasFiniteLocalizedSkeinModule_iff_isSumOfCyclic
    {μ : Module.End (LaurentPolynomial ℂ)
      (SkeinModule o (LaurentPolynomial ℂ) (isUnit_T (R := ℂ) 1).unit)}
    (h : IsMeridianOperator K o (isUnit_T (R := ℂ) 1).unit μ) :
    letI : Algebra (Polynomial (LaurentPolynomial ℂ)) LocalCoefficientRing :=
      meridianHom.toAlgebra
    IsDiscreteValuationRing LocalCoefficientRing ∧
      Irreducible (algebraMap (LaurentPolynomial (LaurentPolynomial ℂ)) LocalCoefficientRing
        (C (1 + T 1))) ∧
      Module.Flat (Polynomial (LaurentPolynomial ℂ)) LocalCoefficientRing ∧
      (HasFiniteLocalizedSkeinModule K ↔
        TensorProduct.IsSumOfCyclic (Polynomial (LaurentPolynomial ℂ)) LocalCoefficientRing
          (algebraMap (LaurentPolynomial (LaurentPolynomial ℂ)) LocalCoefficientRing
            (C (1 + T 1))) (Module.AEval' μ)) :=
  ⟨LocalizedModuleSanity.isDiscreteValuationRing_localCoefficientRing,
    LocalizedModuleSanity.irreducible_one_add_t, LocalizedModuleSanity.flat_meridianHom,
    (hasFiniteLocalizedSkeinModule_iff_of_isMeridianOperator h).trans
      (LocalizedModuleSanity.isLocalizedFinite_iff_hasElementaryDivisors _)⟩

end Conventions

end Skein.LocalizedSkeinSanity
