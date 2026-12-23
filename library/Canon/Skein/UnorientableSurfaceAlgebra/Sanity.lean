/-
Tests for the skein algebra of an unorientable surface at `A = ±1`.
-/
import Canon.Skein.UnorientableSurfaceAlgebra
import Canon.Skein.UnionProduct.Sanity
import Canon.Lemmas.Manifold.IBundleTotalSpace
import Canon.Lemmas.Manifold3.MappingTorus.Thickening
import Canon.Lemmas.Skein.BallExistence
import Canon.Lemmas.Skein.CharacterRing.Assembly
import Canon.Lemmas.Skein.CharacterRing.Isomorphism
import Canon.Lemmas.Skein.Fibred.ZeroSection
import Canon.Lemmas.Skein.UnionProduct

/-!
# Tests for `Skein.SkeinModule.IsUnorientableSurfaceProduct`

* The product: the product of the classes of two framed links is the class of the union of any
  two disjoint framed links isotopic to them, and two choices of disjoint copies have unions with
  the same class; the product is commutative and associative and the empty link is its unit.
* `A = ±1`: two framed links which differ by a crossing change have the same class; a trivial
  framed knot is `-2` times the empty link and its square is `4` times the empty link.
* The bundle: the total space is a compact Hausdorff manifold of dimension three, its zero
  sections lie in its interior, and it contains a trivial framed knot.
* Uniqueness: over a connected surface and at `A = -1` there is at most one product.
* The Klein bottle: the twisted bundle of intervals over the Klein bottle, with its orientation,
  has exactly one product over the complex numbers at `A = -1`; in this algebra the square of a
  trivial framed knot is not the knot.
* Failing cases: the zero map and the opposite of the product are not the product; an oriented
  surface has no algebra of this kind, and neither has the Klein bottle at `A = i`.
* The link with `Skein.SkeinModule.IsUnionProduct`.
-/

namespace Skein.UnorientableSurfaceAlgebraSanity

open scoped Manifold ContDiff
open Skein.UnionProductSanity

universe uM uR

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type uM} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H' F] [IsManifold J ∞ F]
  {o : Manifold.Orientation I M} {R : Type uR} [CommRing R] {A : Rˣ} {p : M → F}
  {μ : SkeinModule o R A →ₗ[R] SkeinModule o R A →ₗ[R] SkeinModule o R A}

/-! ### The product -/

/-- **The product of two framed links.**  In the skein algebra of a closed unorientable surface
the product of the classes of two framed links `L₁` and `L₂` is the class of `L₁' ∪ L₂'`, for
any two disjoint framed links `L₁'` and `L₂'` isotopic to `L₁` and `L₂`. -/
theorem mul_mk_mk_of_isotopic [T2Space M] (h : SkeinModule.IsUnorientableSurfaceProduct J p μ)
    {L₁ L₂ L₁' L₂' L : FramedLink I M} (h₁ : L₁.IsotopicB L₁') (h₂ : L₂.IsotopicB L₂')
    (hd : Disjoint (L₁' : Set M) (L₂' : Set M))
    (hu : (L : Set M) = (L₁' : Set M) ∪ (L₂' : Set M)) :
    μ (SkeinModule.mk o R A L₁) (SkeinModule.mk o R A L₂) = SkeinModule.mk o R A L := by
  rw [SkeinModule.mk_eq_of_isotopic o R A h₁, SkeinModule.mk_eq_of_isotopic o R A h₂]
  exact isUnionProduct_mk_mk h.isUnionProduct hd hu

/-- **The product does not depend on the disjoint representatives.**  When the skein algebra of
a closed unorientable surface exists, two choices of disjoint framed links isotopic to `L₁` and
`L₂` have unions with the same class in the skein module. -/
theorem mk_union_eq_mk_union [T2Space M] (h : SkeinModule.IsUnorientableSurfaceProduct J p μ)
    {L₁ L₂ K₁ K₂ K K₁' K₂' K' : FramedLink I M} (h₁ : L₁.IsotopicB K₁) (h₂ : L₂.IsotopicB K₂)
    (hd : Disjoint (K₁ : Set M) (K₂ : Set M)) (hu : (K : Set M) = (K₁ : Set M) ∪ (K₂ : Set M))
    (h₁' : L₁.IsotopicB K₁') (h₂' : L₂.IsotopicB K₂')
    (hd' : Disjoint (K₁' : Set M) (K₂' : Set M))
    (hu' : (K' : Set M) = (K₁' : Set M) ∪ (K₂' : Set M)) :
    SkeinModule.mk o R A K = SkeinModule.mk o R A K' := by
  rw [← mul_mk_mk_of_isotopic h h₁ h₂ hd hu, mul_mk_mk_of_isotopic h h₁' h₂' hd' hu']

/-- **No ordering of the factors.**  The product of the skein algebra of a closed unorientable
surface is commutative and associative, and the class of the empty link is its unit. -/
theorem mul_comm_assoc_one [T2Space M] (h : SkeinModule.IsUnorientableSurfaceProduct J p μ)
    (x y z : SkeinModule o R A) :
    μ x y = μ y x ∧ μ (μ x y) z = μ x (μ y z) ∧ μ (SkeinModule.mk o R A ∅) x = x :=
  ⟨(isUnionProduct_comm_assoc h.isUnionProduct x y z).1,
    (isUnionProduct_comm_assoc h.isUnionProduct x y z).2,
    (isUnionProduct_mk_empty h.isUnionProduct x).1⟩

/-! ### The parameter -/

/-- In the skein algebra of a closed unorientable surface the parameter is its own inverse. -/
theorem inv_eq_self [T2Space M] (h : SkeinModule.IsUnorientableSurfaceProduct J p μ) : A⁻¹ = A := by
  rcases h.eq_one_or_eq_neg_one with rfl | rfl
  · exact inv_one
  · exact inv_neg_one

/-- **Crossing changes.**  Because `A = ±1`, two framed links which differ by a change of
crossing have the same class: if `(L₊, L₀, L∞)` is a skein triple and `L₋` has the same two
smoothings in the other order, so that `(L₋, L∞, L₀)` is a skein triple, then `L₊` and `L₋` have
the same class in the skein module of the bundle. -/
theorem mk_eq_mk_of_crossing_change [T2Space M] (h : SkeinModule.IsUnorientableSurfaceProduct J p μ)
    {Lp Lm L0 Li : FramedLink I M} (hp : IsSkeinTriple o Lp L0 Li)
    (hm : IsSkeinTriple o Lm Li L0) : SkeinModule.mk o R A Lp = SkeinModule.mk o R A Lm := by
  rw [SkeinModule.mk_skeinTriple o R A hp, SkeinModule.mk_skeinTriple o R A hm, inv_eq_self h,
    add_comm]

/-- **A trivial component.**  In the skein module of the bundle over a closed unorientable
surface, at `A = ±1`, the union of a framed link with a trivial framed knot is `-2` times the
link. -/
theorem mk_trivialUnion [T2Space M] (h : SkeinModule.IsUnorientableSurfaceProduct J p μ)
    {L L' : FramedLink I M} (hL : IsTrivialUnion o L L') :
    SkeinModule.mk o R A L' = (-2 : R) • SkeinModule.mk o R A L := by
  have hA : (A : R) * (A : R) = 1 := by
    rcases h.eq_one_or_eq_neg_one with rfl | rfl <;> simp
  rw [SkeinModule.mk_trivialUnion o R A hL, inv_eq_self h, hA, ← neg_smul]
  norm_num

/-- **The square of a trivial knot.**  In the skein algebra of a closed unorientable surface the
product of a trivial framed knot with itself is `4` times the empty link: two links are
multiplied by taking the union of disjoint copies of them, and the union of two disjoint trivial
knots is not a trivial knot. -/
theorem mul_self_trivialKnot [T2Space M] (h : SkeinModule.IsUnorientableSurfaceProduct J p μ)
    {O : FramedLink I M} (hO : IsTrivialUnion o ∅ O) :
    μ (SkeinModule.mk o R A O) (SkeinModule.mk o R A O) = (4 : R) • SkeinModule.mk o R A ∅ := by
  rw [mk_trivialUnion h hO, LinearMap.map_smul₂, map_smul,
    (mul_comm_assoc_one h (SkeinModule.mk o R A ∅) 0 0).2.2, smul_smul]
  norm_num

/-! ### The bundle -/

/-- The surface of a skein algebra of a closed unorientable surface is not empty. -/
theorem nonempty_base [T2Space M] (h : SkeinModule.IsUnorientableSurfaceProduct J p μ) : Nonempty F
    := by
  by_contra hF
  rw [not_nonempty_iff] at hF
  exact h.not_isOrientable ⟨⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩⟩

/-- **The total space is a 3-manifold.**  The bundle of intervals over a closed unorientable
surface whose skein module carries the skein algebra of the surface has dimension three. -/
theorem finrank_eq_three [T2Space M] (h : SkeinModule.IsUnorientableSurfaceProduct J p μ) :
    Module.finrank ℝ E = 3 := by
  obtain ⟨s, hs⟩ := h.exists_isIBundleWithZeroSection
  have : Nonempty F := nonempty_base h
  rw [hs.finrank_eq, h.finrank_eq_two]

/-- The total space of the bundle is Hausdorff. -/
theorem t2Space_total [T2Space M] (h : SkeinModule.IsUnorientableSurfaceProduct J p μ) : T2Space M
    := by
  obtain ⟨s, hs⟩ := h.exists_isIBundleWithZeroSection
  have := h.t2Space
  exact hs.t2Space

/-- **The total space is compact.**  The bundle of intervals over a closed unorientable surface
whose skein module carries the skein algebra of the surface is compact, as the surface and the
fibre are. -/
theorem compactSpace_total [T2Space M] (h : SkeinModule.IsUnorientableSurfaceProduct J p μ) :
    CompactSpace M := by
  obtain ⟨s, hs⟩ := h.exists_isIBundleWithZeroSection
  have := h.t2Space
  have := h.compactSpace
  exact hs.compactSpace

/-- **The zero section lies in the interior.**  The surface has no boundary, so every point of a
zero section of the bundle is an interior point of the total space: the boundary of the total
space lies over no point of the section. -/
theorem isInteriorPoint_section [T2Space M] (h : SkeinModule.IsUnorientableSurfaceProduct J p μ)
    {s : F → M} (hs : Manifold.IsIBundleWithZeroSection I J p s) (y : F) :
    I.IsInteriorPoint (s y) := by
  have := t2Space_total h
  have := h.boundaryless
  exact hs.isInteriorPoint_section (BoundarylessManifold.isInteriorPoint (I := J) (x := y))

/-- **Trivial knots exist.**  The bundle over a closed unorientable surface contains a trivial
framed knot: the surface has no boundary, so the points of the zero section are interior points
of the bundle, and a ball around one of them contains a trivial framed knot. -/
theorem exists_isTrivialUnion_empty [T2Space M] (h : SkeinModule.IsUnorientableSurfaceProduct J p μ)
    :
    ∃ O : FramedLink I M, IsTrivialUnion o ∅ O := by
  obtain ⟨s, hs⟩ := h.exists_isIBundleWithZeroSection
  have := t2Space_total h
  have := h.boundaryless
  obtain ⟨y⟩ := nonempty_base h
  exact exists_isTrivialUnion o (finrank_eq_three h) ∅
    (hs.isInteriorPoint_section (BoundarylessManifold.isInteriorPoint (I := J) (x := y)))

/-! ### Uniqueness -/

/-- **The product is unique at `A = -1`.**  Over a connected closed unorientable surface and at
`A = -1`, the skein module of the bundle has at most one product of the skein algebra of the
surface: any two framed links have the same classes as two disjoint framed links, whose product
is the class of their union. -/
theorem eq_of_isUnorientableSurfaceProduct [T2Space M] [ConnectedSpace F]
    {μ μ' : SkeinModule o R (-1) →ₗ[R] SkeinModule o R (-1) →ₗ[R] SkeinModule o R (-1)}
    (h : SkeinModule.IsUnorientableSurfaceProduct J p μ)
    (h' : SkeinModule.IsUnorientableSurfaceProduct J p μ') : μ = μ' := by
  obtain ⟨s, hs⟩ := h.exists_isIBundleWithZeroSection
  have := t2Space_total h
  have := hs.connectedSpace
  refine SkeinModule.hom_ext o R (-1) fun L => SkeinModule.hom_ext o R (-1) fun L' => ?_
  obtain ⟨L₁, L₂, L'', h₁, h₂, hd, hu⟩ :=
    SkeinModule.exists_mk_eq_mk_disjoint o (finrank_eq_three h) R L L'
  rw [← h₁, ← h₂, isUnionProduct_mk_mk h.isUnionProduct hd hu,
    isUnionProduct_mk_mk h'.isUnionProduct hd hu]

/-! ### Failing cases and the link with the product under disjoint union -/

/-- A failing case: an oriented surface has no skein algebra of this kind.  Its skein algebra is
the skein module of its product with an interval, in which the first of two links is placed
above the second. -/
theorem not_isUnorientableSurfaceProduct_of_orientation [T2Space M] (oF : Manifold.Orientation J F)
    :
    ¬ SkeinModule.IsUnorientableSurfaceProduct J p μ :=
  fun h => h.not_isOrientable ⟨oF⟩

/-- **The link with the product under disjoint union.**  For a smooth bundle of intervals with
zero section over a closed unorientable surface whose total space is oriented, and for
`A = ±1`, a bilinear map on the skein module of the total space is the product of the skein
algebra of the surface if and only if it is the product under disjoint union. -/
theorem isUnorientableSurfaceProduct_iff_isUnionProduct [T2Space M] [T2Space F] [CompactSpace F]
    [BoundarylessManifold J F] (hA : A = 1 ∨ A = -1) (hF : Module.finrank ℝ E' = 2)
    (hno : ¬ Manifold.IsOrientableB J F) {s : F → M}
    (hps : Manifold.IsIBundleWithZeroSection I J p s) :
    SkeinModule.IsUnorientableSurfaceProduct J p μ ↔ SkeinModule.IsUnionProduct μ :=
  ⟨fun h => h.isUnionProduct,
    fun h => ⟨h, ⟨s, hps⟩, hno, hF, inferInstance, inferInstance, inferInstance, hA⟩⟩

end General

/-! ### The Klein bottle -/

section Klein

open Manifold

/-- **The skein algebra of the Klein bottle at `A = -1`.**  The twisted bundle of intervals over
the Klein bottle, the mapping torus of `(z, u) ↦ (z⁻¹, 1 - u)` on the annulus, is an oriented
3-manifold, and its skein module over the complex numbers at `A = -1` has exactly one product
of the skein algebra of the Klein bottle. -/
theorem existsUnique_isUnorientableSurfaceProduct_klein :
    ∃! μ : SkeinModule KleinThickening.orientation ℂ (-1) →ₗ[ℂ]
        SkeinModule KleinThickening.orientation ℂ (-1) →ₗ[ℂ]
        SkeinModule KleinThickening.orientation ℂ (-1),
      SkeinModule.IsUnorientableSurfaceProduct ((𝓡 1).prod 𝓘(ℝ, ℝ)) KleinThickening.proj μ := by
  obtain ⟨x⟩ : Nonempty KleinThickening := inferInstance
  obtain ⟨e, he⟩ := exists_linearEquiv_groupSkeinAlgebra KleinThickening.orientation
    KleinThickening.finrank_model x
  have he' : SkeinModule.IsUnionAlgebra e :=
    SkeinModule.isUnionAlgebra_of_forall_eq_prod x
      (fun γ => -CharacterVariety.GroupSkeinAlgebra.of ℂ γ) he
  obtain ⟨μ, hμ, -⟩ := exists_isUnionProduct_of_isUnionAlgebra he'
  have h : SkeinModule.IsUnorientableSurfaceProduct ((𝓡 1).prod 𝓘(ℝ, ℝ))
      KleinThickening.proj μ :=
    ⟨hμ, ⟨KleinThickening.zero, KleinThickening.isIBundleWithZeroSection⟩,
      KleinSurface.not_isOrientable, KleinSurface.finrank_model, inferInstance, inferInstance,
      ModelWithCorners.Boundaryless.of_boundary_eq_empty KleinSurface.boundary_eq_empty,
      Or.inr rfl⟩
  exact ⟨μ, h, fun μ' h' => eq_of_isUnorientableSurfaceProduct h' h⟩

/-- **A product which is not a union.**  In the skein algebra of the Klein bottle over the
complex numbers at `A = -1` there is a trivial framed knot `O` whose class is `-2` times the
empty link and whose square is `4` times the empty link.  The square is not the class of `O`,
although `O` is the union of `O` with itself: the rule for unions holds for disjoint links
only. -/
theorem exists_knot_mul_self_ne_klein
    {μ : SkeinModule KleinThickening.orientation ℂ (-1) →ₗ[ℂ]
      SkeinModule KleinThickening.orientation ℂ (-1) →ₗ[ℂ]
      SkeinModule KleinThickening.orientation ℂ (-1)}
    (h : SkeinModule.IsUnorientableSurfaceProduct ((𝓡 1).prod 𝓘(ℝ, ℝ)) KleinThickening.proj μ) :
    ∃ O : FramedLink (((𝓡 1).prod (𝓡∂ 1)).prod 𝓘(ℝ, ℝ)) KleinThickening,
      IsTrivialUnion KleinThickening.orientation ∅ O ∧
      SkeinModule.mk KleinThickening.orientation ℂ (-1) O =
        (-2 : ℂ) • SkeinModule.mk KleinThickening.orientation ℂ (-1) ∅ ∧
      μ (SkeinModule.mk KleinThickening.orientation ℂ (-1) O)
          (SkeinModule.mk KleinThickening.orientation ℂ (-1) O) =
        (4 : ℂ) • SkeinModule.mk KleinThickening.orientation ℂ (-1) ∅ ∧
      μ (SkeinModule.mk KleinThickening.orientation ℂ (-1) O)
          (SkeinModule.mk KleinThickening.orientation ℂ (-1) O) ≠
        SkeinModule.mk KleinThickening.orientation ℂ (-1) O := by
  obtain ⟨O, hO⟩ := exists_isTrivialUnion_empty h
  refine ⟨O, hO, mk_trivialUnion h hO, mul_self_trivialKnot h hO, fun hne => ?_⟩
  rw [mul_self_trivialKnot h hO, mk_trivialUnion h hO] at hne
  have hA : (((-1 : ℂˣ) : ℂˣ) : ℂ) ^ 3 = -1 := by norm_num
  have := SkeinModule.smul_mk_empty_injective KleinThickening.orientation ℂ (-1) hA hne
  norm_num at this

/-- A failing case: the zero map is not the product of the skein algebra of the Klein bottle,
since the class of the empty link is not zero. -/
theorem not_isUnorientableSurfaceProduct_zero_klein :
    ¬ SkeinModule.IsUnorientableSurfaceProduct ((𝓡 1).prod 𝓘(ℝ, ℝ)) KleinThickening.proj
      (0 : SkeinModule KleinThickening.orientation ℂ (-1) →ₗ[ℂ]
        SkeinModule KleinThickening.orientation ℂ (-1) →ₗ[ℂ]
        SkeinModule KleinThickening.orientation ℂ (-1)) :=
  fun h => not_isUnionProduct_zero (by norm_num) h.isUnionProduct

/-- A failing case: the opposite of the product of the skein algebra of the Klein bottle is not
the product, since the square of the empty link would be minus the empty link. -/
theorem not_isUnorientableSurfaceProduct_neg_klein
    {μ : SkeinModule KleinThickening.orientation ℂ (-1) →ₗ[ℂ]
      SkeinModule KleinThickening.orientation ℂ (-1) →ₗ[ℂ]
      SkeinModule KleinThickening.orientation ℂ (-1)}
    (h : SkeinModule.IsUnorientableSurfaceProduct ((𝓡 1).prod 𝓘(ℝ, ℝ)) KleinThickening.proj μ) :
    ¬ SkeinModule.IsUnorientableSurfaceProduct ((𝓡 1).prod 𝓘(ℝ, ℝ)) KleinThickening.proj (-μ) :=
  fun h' => not_isUnionProduct_neg (by norm_num) two_ne_zero h.isUnionProduct h'.isUnionProduct

/-- A failing case: at `A = i`, which is neither `1` nor `-1`, no bilinear map on the skein
module of the twisted bundle over the Klein bottle is the product of a skein algebra of the
Klein bottle. -/
theorem not_isUnorientableSurfaceProduct_klein_I
    (μ : SkeinModule KleinThickening.orientation ℂ (Units.mk0 Complex.I Complex.I_ne_zero) →ₗ[ℂ]
      SkeinModule KleinThickening.orientation ℂ (Units.mk0 Complex.I Complex.I_ne_zero) →ₗ[ℂ]
      SkeinModule KleinThickening.orientation ℂ (Units.mk0 Complex.I Complex.I_ne_zero)) :
    ¬ SkeinModule.IsUnorientableSurfaceProduct ((𝓡 1).prod 𝓘(ℝ, ℝ)) KleinThickening.proj μ := by
  intro h
  rcases h.eq_one_or_eq_neg_one with h1 | h1
  · have := congrArg (fun u : ℂˣ => (u : ℂ).re) h1
    simp at this
  · have := congrArg (fun u : ℂˣ => (u : ℂ).im) h1
    simp at this

end Klein

end Skein.UnorientableSurfaceAlgebraSanity
