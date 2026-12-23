/-
Tests for the skein module of a marked surface.
-/
import Canon.Skein.MarkedSkeinModule
import Canon.Skein.DiagramSkein.Witnesses.FigureEight
import Canon.Skein.SurfaceDiagram.Witnesses.Circle
import Canon.Lemmas.Skein.HalfPlaneDisc
import Canon.Lemmas.Skein.HalfPlaneInclusion
import Canon.Lemmas.Skein.MarkedClosed
import Canon.Lemmas.Skein.MarkedEmpty
import Canon.Lemmas.Skein.MarkedRetraction
import Canon.Lemmas.Skein.MarkedOrderSkein
import Canon.Skein.MarkedSurface
import Canon.Lemmas.Skein.HalfPlaneEmptyLink
import Canon.Lemmas.Skein.ComplexPlaneBracket
import Canon.Lemmas.Skein.AnnulusPowerBasis
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.ZMod.Basic

/-!
# Tests for the skein module of a marked surface

* Presentation: isotopic links have the same class, the classes satisfy the skein relation and
  the relation removing a trivial framed knot, they span the module, and a function on links with
  these three properties extends in exactly one way to a linear map (the universal property).
* Algebra structure: the product of two classes is the class of the stack, the unit is the class
  of the empty link, and the scalars act through multiples of the unit.
* Values: when `A + A⁻¹ = 1` there is a linear functional with value `1` on every link, so no
  class of a link is zero; when `A ^ 4 = -1` there is a linear functional giving the coefficient
  of the empty link, so the unit is not zero and is not the class of a non-empty link.
* In the thickened half-plane with two marked points, for a semicircular band and a closed band
  given in coordinates: the class of the closed band, a trivial framed knot, is `-(A² + A⁻²)`,
  the class of the semicircular band next to it is that multiple of the class of the band, the
  product of two semicircular bands is computed, and the class of the band is neither zero nor
  the unit over suitable fields.
* The skein algebra of the surface maps to the opposite of the skein algebra of the marked
  surface, the first factor of a product of framed links lying on top and the second factor of
  a product of links of a marked surface; this map is injective, and without marked points it is
  an isomorphism of algebras.  For the
  kink, a framed knot with one crossing in the thickened half-plane: the skein relation at its
  crossing, the classes of its two smoothings, and the framing relation: its class is `-A³`
  times the class of a trivial framed knot.
* Which smoothing carries `A`: at a primitive twelfth root of unity, for every skein triple of
  the half-plane without marked points, the class of `L₊` is not `A⁻¹` times the class of `L₀`
  plus `A` times the class of `L∞`.
* The presentation of the skein module by diagrams on the surface
  (`Skein.DiagramSkeinModule`): the trivial loop and the kink have the same values in the two
  presentations.
* Values at every unit `A` of every ring: in the half-plane, with any marked points, the
  multiples of the unit form a copy of the ground ring, so over `ℤ` at `A = 1` and at the
  generic parameter of the Laurent polynomials the kink and the untwisted loop differ; for the
  plane the skein algebra is the ground ring, free on the empty link; for the annulus it is the
  polynomial ring in the core.
* Order of the factors: two bands over one marked point do not commute, and the product in
  each order is the stack with the first factor below.
* The classes of bands with ends are kept: the semicircular band at `A = 3` modulo `7` is not
  zero.
-/

namespace Skein.MarkedSkeinSanity

open scoped Manifold ContDiff
open Set HalfPlaneBand

section Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F] {B : Set F} (o : Manifold.Orientation I F)
  (R : Type*) [CommRing R] (A : Rˣ)

/-- Isotopic links have the same class in the skein module. -/
theorem mk_eq_mk_of_isotopic {L L' : MarkedLink I B} (h : L.IsotopicB L') :
    MarkedSkeinModule.mk o R A L = MarkedSkeinModule.mk o R A L' :=
  congrArg (fun q => (Submodule.Quotient.mk (Finsupp.single q (1 : R)) :
    MarkedSkeinModule o B R A)) (Quot.sound h)

/-- The skein relation: the class of `L₊` is `A` times the class of `L₀` plus `A⁻¹` times the
class of `L∞`. -/
theorem mk_skein {Lp L0 Li : MarkedLink I B} (h : MarkedLink.IsSkeinTriple o Lp L0 Li) :
    MarkedSkeinModule.mk o R A Lp =
      (A : R) • MarkedSkeinModule.mk o R A L0 +
        ((A⁻¹ : Rˣ) : R) • MarkedSkeinModule.mk o R A Li := by
  have hx : Finsupp.single (MarkedLinkClass.mk Lp) (1 : R) -
      (A : R) • Finsupp.single (MarkedLinkClass.mk L0) 1 -
      ((A⁻¹ : Rˣ) : R) • Finsupp.single (MarkedLinkClass.mk Li) 1 ∈
      Submodule.span R (markedSkeinRelators o B R A) :=
    Submodule.subset_span (Or.inl ⟨Lp, L0, Li, h, rfl⟩)
  have h0 := (Submodule.Quotient.mk_eq_zero _).2 hx
  rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul,
    Submodule.Quotient.mk_smul, sub_sub, sub_eq_zero] at h0
  exact h0

/-- A trivial framed knot can be removed at the cost of the factor `-(A² + A⁻²)`. -/
theorem mk_trivialUnion {L L' : MarkedLink I B} (h : MarkedLink.IsTrivialUnion o L L') :
    MarkedSkeinModule.mk o R A L' =
      -((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
        MarkedSkeinModule.mk o R A L := by
  have hx : Finsupp.single (MarkedLinkClass.mk L') (1 : R) +
      ((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
        Finsupp.single (MarkedLinkClass.mk L) 1 ∈
      Submodule.span R (markedSkeinRelators o B R A) :=
    Submodule.subset_span (Or.inr ⟨L, L', h, rfl⟩)
  have h0 := (Submodule.Quotient.mk_eq_zero _).2 hx
  rw [Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul, add_eq_zero_iff_eq_neg] at h0
  exact h0.trans (neg_smul _ _).symm

/-- The classes of the links span the skein module. -/
theorem span_range_mk :
    Submodule.span R (Set.range (MarkedSkeinModule.mk o R A :
      MarkedLink I B → MarkedSkeinModule o B R A)) = ⊤ := by
  have h : Set.range (MarkedSkeinModule.mk o R A : MarkedLink I B → MarkedSkeinModule o B R A) =
      Set.range fun q : MarkedLinkClass I B => (Submodule.Quotient.mk (Finsupp.single q (1 : R)) :
        (MarkedLinkClass I B →₀ R) ⧸ Submodule.span R (markedSkeinRelators o B R A)) := by
    ext x
    constructor
    · rintro ⟨L, rfl⟩
      exact ⟨MarkedLinkClass.mk L, rfl⟩
    · rintro ⟨q, rfl⟩
      obtain ⟨L, rfl⟩ := MarkedLinkClass.mk_surjective q
      exact ⟨L, rfl⟩
  exact (congrArg (Submodule.span R) h).trans (RelatorAlgebra.span_range_mk_single _)

/-- **The universal property.**  A function on links with values in an `R`-module which takes
the same value on isotopic links, satisfies the skein relation and the relation removing a
trivial framed knot, extends in exactly one way to a linear map on the skein module. -/
theorem existsUnique_lift {N : Type*} [AddCommGroup N] [Module R N] (f : MarkedLink I B → N)
    (hiso : ∀ L L' : MarkedLink I B, L.IsotopicB L' → f L = f L')
    (hskein : ∀ Lp L0 Li : MarkedLink I B, MarkedLink.IsSkeinTriple o Lp L0 Li →
      f Lp = (A : R) • f L0 + ((A⁻¹ : Rˣ) : R) • f Li)
    (htriv : ∀ L L' : MarkedLink I B, MarkedLink.IsTrivialUnion o L L' →
      f L' = -((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • f L) :
    ∃! φ : MarkedSkeinModule o B R A →ₗ[R] N, ∀ L, φ (MarkedSkeinModule.mk o R A L) = f L := by
  obtain ⟨φ, hφ⟩ := MarkedSkeinModule.exists_lift o R A f hiso hskein htriv
  refine ⟨φ, hφ, fun ψ hψ => LinearMap.ext_on (span_range_mk o R A) ?_⟩
  rintro _ ⟨L, rfl⟩
  exact (hψ L).trans (hφ L).symm

/-- The product of the classes of two links is the class of the second stacked on top of the
first. -/
theorem mk_mul_mk (L₁ L₂ : MarkedLink I B) :
    MarkedSkeinModule.mk o R A L₁ * MarkedSkeinModule.mk o R A L₂ =
      MarkedSkeinModule.mk o R A (L₁.stack L₂) := by
  refine (RelatorAlgebra.mk_single_mul_mk_single _
    (mapDomain_mul_left_mem_span_markedSkeinRelators o B R A)
    (mapDomain_mul_right_mem_span_markedSkeinRelators o B R A) _ _ 1 1).trans ?_
  rw [mul_one, MarkedLinkClass.mk_mul_mk]
  rfl

/-- The unit of the skein algebra is the class of the empty link. -/
theorem one_eq_mk :
    (1 : MarkedSkeinModule o B R A) = MarkedSkeinModule.mk o R A (MarkedLink.empty I B) :=
  rfl

/-- The ground ring maps to the skein algebra through the multiples of the class of the empty
link. -/
theorem algebraMap_eq (r : R) :
    algebraMap R (MarkedSkeinModule o B R A) r =
      r • MarkedSkeinModule.mk o R A (MarkedLink.empty I B) := by
  rw [Algebra.algebraMap_eq_smul_one]
  rfl

/-- The skein algebra of the surface maps to the opposite of the skein algebra of the marked
surface: there is a homomorphism of algebras which sends the class of every framed link of the
thickened surface to its class as a link of the marked surface.  The opposite appears because
the two products stack links in the two orders: in the skein algebra of the surface the first
factor lies on top, in the skein algebra of the marked surface the second. -/
theorem exists_algHom_skeinAlgebra [T2Space F] (B : Set F) :
    ∃ f : SkeinAlgebra o R A →ₐ[R] (MarkedSkeinModule o B R A)ᵐᵒᵖ,
      ∀ (K : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (L : MarkedLink I B),
        (K : Set (F × ℝ)) = L.1 →
          f (SkeinModule.mk (thickenedOrientation o) R A K) =
            MulOpposite.op (MarkedSkeinModule.mk o R A L) :=
  MarkedSkeinModule.exists_algHom_skeinAlgebra o R A B

/-- Without marked points the skein algebra of the marked surface is the opposite of the skein
algebra of the surface: there is an isomorphism of algebras which sends the class of every link
to the class of the framed link of the thickened surface with the same points.  In the skein
algebra of the surface the first factor of a product lies on top, in the skein algebra of the
marked surface the second. -/
theorem exists_algEquiv_skeinAlgebra [T2Space F] :
    ∃ e : MarkedSkeinModule o (∅ : Set F) R A ≃ₐ[R] (SkeinAlgebra o R A)ᵐᵒᵖ,
      ∀ (L : MarkedLink I (∅ : Set F)) (K : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)),
        (K : Set (F × ℝ)) = L.1 →
          e (MarkedSkeinModule.mk o R A L) =
            MulOpposite.op (SkeinModule.mk (thickenedOrientation o) R A K) := by
  obtain ⟨e, he, hmul⟩ := exists_linearEquiv_skeinModule o R A
  exact ⟨AlgEquiv.ofLinearEquiv (e.trans (MulOpposite.opLinearEquiv R))
    (congrArg MulOpposite.op (he (MarkedLink.empty I ∅) ∅ rfl))
    fun x y => congrArg MulOpposite.op (hmul x y),
    fun L K h => congrArg MulOpposite.op (he L K h)⟩

/-- When `A + A⁻¹ = 1` there is a linear functional on the skein module with value `1` on the
class of every link. -/
theorem exists_augmentation (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) :
    ∃ ε : MarkedSkeinModule o B R A →ₗ[R] R,
      ∀ L : MarkedLink I B, ε (MarkedSkeinModule.mk o R A L) = 1 :=
  ⟨RelatorFunctional.lift _ _ (linearCombination_one_of_mem_markedSkeinRelators o B hA),
    fun _ => (RelatorFunctional.lift_mk_single _ _ _).trans (mul_one 1)⟩

/-- When `A + A⁻¹ = 1` and the ground ring is not trivial, the class of a link is not zero. -/
theorem mk_ne_zero [Nontrivial R] (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) (L : MarkedLink I B) :
    MarkedSkeinModule.mk o R A L ≠ 0 := by
  obtain ⟨ε, hε⟩ := exists_augmentation o R A (B := B) hA
  intro h
  have h1 := hε L
  rw [h, map_zero] at h1
  exact zero_ne_one h1

/-- When `A ^ 4 = -1` there is a linear functional on the skein module with value `1` on the
unit, the class of the empty link, and `0` on the class of every non-empty link. -/
theorem exists_emptyCoefficient (hA : (A : R) ^ 4 = -1) :
    ∃ ε : MarkedSkeinModule o B R A →ₗ[R] R, ε 1 = 1 ∧
      ∀ L : MarkedLink I B, L.1.Nonempty → ε (MarkedSkeinModule.mk o R A L) = 0 := by
  refine ⟨(Submodule.span R (markedSkeinRelators o B R A)).liftQ (Finsupp.lapply 1)
    (Submodule.span_le.2 fun x hx => apply_one_of_mem_markedSkeinRelators o B hA x hx), ?_,
    fun L hL => ?_⟩
  · exact Finsupp.single_eq_same
  · have hne : (1 : MarkedLinkClass I B) ≠ MarkedLinkClass.mk L := fun h =>
      hL.ne_empty ((MarkedLinkClass.mk_eq_one_iff L).1 h.symm)
    exact Finsupp.single_eq_of_ne hne

/-- When `A ^ 4 = -1` and the ground ring is not trivial, the skein algebra is not the zero
ring. -/
theorem nontrivial_of_pow_four [Nontrivial R] (hA : (A : R) ^ 4 = -1) :
    Nontrivial (MarkedSkeinModule o B R A) := by
  obtain ⟨ε, hε, -⟩ := exists_emptyCoefficient o R A (B := B) hA
  refine ⟨⟨1, 0, fun h => ?_⟩⟩
  rw [h, map_zero] at hε
  exact zero_ne_one hε

/-- When `A ^ 4 = -1` and the ground ring is not trivial, the class of a non-empty link is not
the unit. -/
theorem mk_ne_one [Nontrivial R] (hA : (A : R) ^ 4 = -1) {L : MarkedLink I B}
    (hL : L.1.Nonempty) : MarkedSkeinModule.mk o R A L ≠ 1 := by
  obtain ⟨ε, hε, hε'⟩ := exists_emptyCoefficient o R A (B := B) hA
  intro h
  have h1 := hε' L hL
  rw [h, hε] at h1
  exact one_ne_zero h1

/-- For a marked surface, with its own orientation, the definition gives the module of the
source: the classes of the links span it and satisfy the two Kauffman bracket relations. -/
theorem span_and_relations_markedSurface {G : Type*} [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace (EuclideanHalfSpace 2) G]
    [IsManifold (𝓡∂ 2) ∞ G] {P : Set G} (S : MarkedSurface G P) :
    Submodule.span R (Set.range (MarkedSkeinModule.mk S.orientation R A :
        MarkedLink (𝓡∂ 2) P → MarkedSkeinModule S.orientation P R A)) = ⊤ ∧
      (∀ Lp L0 Li : MarkedLink (𝓡∂ 2) P, MarkedLink.IsSkeinTriple S.orientation Lp L0 Li →
        MarkedSkeinModule.mk S.orientation R A Lp =
          (A : R) • MarkedSkeinModule.mk S.orientation R A L0 +
            ((A⁻¹ : Rˣ) : R) • MarkedSkeinModule.mk S.orientation R A Li) ∧
      ∀ L L' : MarkedLink (𝓡∂ 2) P, MarkedLink.IsTrivialUnion S.orientation L L' →
        MarkedSkeinModule.mk S.orientation R A L' =
          -((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
            MarkedSkeinModule.mk S.orientation R A L :=
  ⟨span_range_mk S.orientation R A, fun _ _ _ h => mk_skein S.orientation R A h,
    fun _ _ h => mk_trivialUnion S.orientation R A h⟩

/-- The homomorphism from the skein algebra of the surface which sends the class of every framed
link to its class as a link of the marked surface is injective. -/
theorem injective_of_algHom_skeinAlgebra [T2Space F]
    {f : SkeinAlgebra o R A →ₐ[R] (MarkedSkeinModule o B R A)ᵐᵒᵖ}
    (hf : ∀ (K : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (L : MarkedLink I B),
      (K : Set (F × ℝ)) = L.1 →
        f (SkeinModule.mk (thickenedOrientation o) R A K) =
          MulOpposite.op (MarkedSkeinModule.mk o R A L)) :
    Function.Injective f :=
  fun _ _ hxy => (MarkedSkeinModule.injective_of_forall_mk o R A
    (f := (MulOpposite.opLinearEquiv R).symm.toLinearMap ∘ₗ f.toLinearMap)
    fun K L h => congrArg MulOpposite.unop (hf K L h)).1 (congrArg MulOpposite.unop hxy)

end Module

section HalfPlane

/-- The semicircular band at height `z` in the thickened closed half-plane, in coordinates: the
points at height `z` over the points `(r sin (π t), -r cos (π t))` of the half-plane with
`r = 7 / 8 + s / 4`, for `0 ≤ t ≤ 1` and `-1 ≤ s ≤ 1`.  It is a band around a half-circle of
radius `1` from the boundary point `(0, -1)` to the boundary point `(0, 1)`. -/
def arc (z : ℝ) : Set (EuclideanHalfSpace 2 × ℝ) :=
  {q | q.2 = z ∧ ∃ t ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc (-1 : ℝ) 1,
    q.1.val 0 = (7 / 8 + s / 4) * Real.sin (Real.pi * t) ∧
    q.1.val 1 = -((7 / 8 + s / 4) * Real.cos (Real.pi * t))}

/-- A closed band at height `0` in the interior of the thickened closed half-plane, in
coordinates: the points at height `0` over the points `(exp u, v)` of the half-plane with
`1 ≤ u² + v² ≤ 4`. -/
def loop : Set (EuclideanHalfSpace 2 × ℝ) :=
  {q | q.2 = 0 ∧ ∃ u v : ℝ, 1 ≤ u * u + v * v ∧ u * u + v * v ≤ 4 ∧
    q.1.val 0 = Real.exp u ∧ q.1.val 1 = v}

theorem arc_eq (z : ℝ) : arc z = (arcBand 1 fun _ => z) '' bandRect := by
  rw [image_arcBand_bandRect one_pos]
  simp only [arc, one_mul]

theorem loop_eq : loop = halfPlaneBall '' standardAnnulus :=
  image_halfPlaneBall_standardAnnulus.symm

theorem isMarkedLink_arc (z : ℝ) : IsMarkedLink (𝓡∂ 2) markedPair (arc z) := by
  rw [arc_eq]
  exact isMarkedLink_arcBand_markedPair z

theorem isMarkedLink_loop : IsMarkedLink (𝓡∂ 2) markedPair loop := by
  rw [loop_eq]
  exact isOrientedBall_halfPlaneBall.isMarkedLink_image_standardAnnulus

theorem disjoint_ball_arc : Disjoint (halfPlaneBall '' standardBall) (arc 5) :=
  disjoint_image_standardBall fun q hq => by
    rw [hq.1]
    norm_num

theorem isMarkedLink_arc_union_loop : IsMarkedLink (𝓡∂ 2) markedPair (arc 5 ∪ loop) := by
  refine (isMarkedLink_arc 5).union isMarkedLink_loop ?_
  rw [loop_eq]
  exact (disjoint_ball_arc.mono_left (image_mono standardAnnulus_subset_standardBall)).symm

/-- The semicircular band at height `z`, as a link of the half-plane with the two marked points
`(0, -1)` and `(0, 1)`. -/
def arcLink (z : ℝ) : MarkedLink (𝓡∂ 2) markedPair :=
  ⟨arc z, isMarkedLink_arc z⟩

/-- The closed band `loop`, as a link of the half-plane with two marked points. -/
def loopLink : MarkedLink (𝓡∂ 2) markedPair :=
  ⟨loop, isMarkedLink_loop⟩

/-- The semicircular band at height `5` together with the closed band `loop`, as a link of the
half-plane with two marked points. -/
def arcLoopLink : MarkedLink (𝓡∂ 2) markedPair :=
  ⟨arc 5 ∪ loop, isMarkedLink_arc_union_loop⟩

theorem arcLink_eq (z : ℝ) :
    arcLink z = ⟨(arcBand 1 fun _ => z) '' bandRect, isMarkedLink_arcBand_markedPair z⟩ :=
  Subtype.ext (arc_eq z)

/-- The class of the closed band `loop`, a trivial framed knot, is `-(A² + A⁻²)` times the
unit. -/
theorem mk_loopLink (R : Type*) [CommRing R] (A : Rˣ) :
    MarkedSkeinModule.mk halfPlaneOrientation R A loopLink =
      -((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
        (1 : MarkedSkeinModule halfPlaneOrientation markedPair R A) :=
  mk_trivialUnion halfPlaneOrientation R A
    ⟨halfPlaneBall, isOrientedBall_halfPlaneBall, disjoint_empty _,
      loop_eq.trans (empty_union _).symm⟩

/-- Over the field with thirteen elements, the class of the trivial framed knot of the
coordinate ball of the thickened half-plane is `-(A² + A⁻²)` times the unit. -/
theorem mk_trivialKnot_zmod_thirteen (A : (ZMod 13)ˣ)
    (h : IsMarkedLink (𝓡∂ 2) markedPair (halfPlaneBall '' standardAnnulus)) :
    MarkedSkeinModule.mk halfPlaneOrientation (ZMod 13) A
        (⟨_, h⟩ : MarkedLink (𝓡∂ 2) markedPair) =
      -((A : ZMod 13) * (A : ZMod 13) +
          ((A⁻¹ : (ZMod 13)ˣ) : ZMod 13) * ((A⁻¹ : (ZMod 13)ˣ) : ZMod 13)) •
        (1 : MarkedSkeinModule halfPlaneOrientation markedPair (ZMod 13) A) :=
  mk_trivialUnion halfPlaneOrientation (ZMod 13) A
    ⟨halfPlaneBall, isOrientedBall_halfPlaneBall, disjoint_empty _, (empty_union _).symm⟩

/-- The class of the semicircular band at height `5` together with the closed band `loop` is
`-(A² + A⁻²)` times the class of the semicircular band. -/
theorem mk_arcLoopLink (R : Type*) [CommRing R] (A : Rˣ) :
    MarkedSkeinModule.mk halfPlaneOrientation R A arcLoopLink =
      -((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
        MarkedSkeinModule.mk halfPlaneOrientation R A (arcLink 5) :=
  mk_trivialUnion halfPlaneOrientation R A
    ⟨halfPlaneBall, isOrientedBall_halfPlaneBall, disjoint_ball_arc,
      congrArg (arc 5 ∪ ·) loop_eq⟩

/-- The kink in the thickened closed half-plane: the image under the coordinate ball
`(u, v, w) ↦ ((exp u, v), w)` of the kink of `ℝ³`, a framed knot with one crossing whose core
winds twice around the third axis.  It is a trivial knot with one more twist of the framing. -/
def kinkLink : MarkedLink (𝓡∂ 2) markedPair :=
  ⟨halfPlaneBall '' (Kink.kink : Set (EuclideanSpace ℝ (Fin 3))),
    isMarkedLink_image_halfPlaneBall markedPair Kink.kink⟩

/-- The `0`-smoothing of the kink in the thickened closed half-plane: the image of the
`0`-smoothing of the kink of `ℝ³`, two unlinked trivial framed knots. -/
def kinkZeroLink : MarkedLink (𝓡∂ 2) markedPair :=
  ⟨halfPlaneBall '' (Kink.kinkZero : Set (EuclideanSpace ℝ (Fin 3))),
    isMarkedLink_image_halfPlaneBall markedPair Kink.kinkZero⟩

/-- The `∞`-smoothing of the kink in the thickened closed half-plane: the image of the
`∞`-smoothing of the kink of `ℝ³`, one trivial framed knot. -/
def kinkInftyLink : MarkedLink (𝓡∂ 2) markedPair :=
  ⟨halfPlaneBall '' (Kink.kinkInfty : Set (EuclideanSpace ℝ (Fin 3))),
    isMarkedLink_image_halfPlaneBall markedPair Kink.kinkInfty⟩

/-- The skein relation at an explicit crossing: the class of the kink is `A` times the class of
its `0`-smoothing plus `A⁻¹` times the class of its `∞`-smoothing. -/
theorem mk_kinkLink_eq_add (R : Type*) [CommRing R] (A : Rˣ) :
    MarkedSkeinModule.mk halfPlaneOrientation R A kinkLink =
      (A : R) • MarkedSkeinModule.mk halfPlaneOrientation R A kinkZeroLink +
        ((A⁻¹ : Rˣ) : R) • MarkedSkeinModule.mk halfPlaneOrientation R A kinkInftyLink :=
  mk_skein halfPlaneOrientation R A
    (isSkeinTriple_image_halfPlaneBall Kink.isSkeinTriple_kink rfl rfl rfl)

/-- The classes of the two smoothings of the kink: two unlinked trivial framed knots have the
class `(A² + A⁻²)²`, one trivial framed knot has the class `-(A² + A⁻²)`. -/
theorem mk_kinkZeroLink_mk_kinkInftyLink (R : Type*) [CommRing R] (A : Rˣ) :
    MarkedSkeinModule.mk halfPlaneOrientation R A kinkZeroLink =
        (((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) *
          ((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R))) •
          (1 : MarkedSkeinModule halfPlaneOrientation markedPair R A) ∧
      MarkedSkeinModule.mk halfPlaneOrientation R A kinkInftyLink =
        -((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
          (1 : MarkedSkeinModule halfPlaneOrientation markedPair R A) :=
  ⟨mk_image_halfPlaneBall R A ((Kink.mk_kinkZero R A).trans (smul_smul _ _ _)) kinkZeroLink rfl,
    mk_image_halfPlaneBall R A ((Kink.mk_kinkInfty R A).trans (neg_smul _ _).symm)
      kinkInftyLink rfl⟩

/-- **The framing relation.**  The class of the kink is `A³ (A² + A⁻²)` times the unit, which is
`-A³` times the class of the trivial framed knot `loop`: one more twist of the framing
multiplies the class by `-A³`, not by `-A⁻³`. -/
theorem mk_kinkLink (R : Type*) [CommRing R] (A : Rˣ) :
    MarkedSkeinModule.mk halfPlaneOrientation R A kinkLink =
        ((A : R) ^ 3 * ((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R))) •
          (1 : MarkedSkeinModule halfPlaneOrientation markedPair R A) ∧
      MarkedSkeinModule.mk halfPlaneOrientation R A kinkLink =
        -((A : R) ^ 3 • MarkedSkeinModule.mk halfPlaneOrientation R A loopLink) := by
  have h := mk_image_kink R A kinkLink rfl
  have key : ∀ (M : Type _) [AddCommGroup M] [Module R M] (a c : R) (x : M),
      (a * c) • x = -(a • (-c • x)) := by
    intro M _ _ a c x
    rw [neg_smul, smul_neg, neg_neg, smul_smul]
  refine ⟨h, ?_⟩
  rw [h, mk_loopLink]
  exact @key (MarkedSkeinModule halfPlaneOrientation markedPair R A) Ring.toAddCommGroup
    Algebra.toModule _ _ _

/-- The product of the classes of the semicircular bands at heights `z₁` and `z₂` is the class
of their stack, which consists of the semicircular bands at heights `-exp (-z₁)` and `exp z₂`:
the second factor lies on top of the first. -/
theorem mk_arcLink_mul_mk_arcLink (R : Type*) [CommRing R] (A : Rˣ) (z₁ z₂ : ℝ) :
    MarkedSkeinModule.mk halfPlaneOrientation R A (arcLink z₁) *
        MarkedSkeinModule.mk halfPlaneOrientation R A (arcLink z₂) =
      MarkedSkeinModule.mk halfPlaneOrientation R A ((arcLink z₁).stack (arcLink z₂)) ∧
    ((arcLink z₁).stack (arcLink z₂)).1 = arc (-Real.exp (-z₁)) ∪ arc (Real.exp z₂) := by
  refine ⟨mk_mul_mk halfPlaneOrientation R A _ _, ?_⟩
  show Prod.map id Height.up '' arc z₂ ∪ Prod.map id Height.down '' arc z₁ = _
  rw [arc_eq, arc_eq, arc_eq, arc_eq, image_image, image_image, union_comm]
  rfl

/-- Over the field with seventeen elements, when `A ^ 4 = -1`, the class of the semicircular
band is not the unit of the skein algebra. -/
theorem mk_arcLink_ne_one (A : (ZMod 17)ˣ) (hA : (A : ZMod 17) ^ 4 = -1) :
    MarkedSkeinModule.mk halfPlaneOrientation (ZMod 17) A (arcLink 0) ≠ 1 :=
  haveI : Fact (1 < 17) := ⟨by norm_num⟩
  mk_ne_one halfPlaneOrientation (ZMod 17) A hA
    (show (arc 0).Nonempty from (arc_eq 0) ▸
      Set.Nonempty.image _ ⟨_, mk_half_mem_bandRect (t := 0) (by simp)⟩)

/-- The hypotheses on `A` are met: `A = 3` satisfies `A + A⁻¹ = 1` in the field with seven
elements, and `A = 2` satisfies `A ^ 4 = -1` in the field with seventeen elements. -/
theorem exists_units :
    (∃ A : (ZMod 7)ˣ, (A : ZMod 7) + ((A⁻¹ : (ZMod 7)ˣ) : ZMod 7) = 1) ∧
      ∃ A : (ZMod 17)ˣ, (A : ZMod 17) ^ 4 = -1 :=
  ⟨⟨Units.mkOfMulEqOne 3 5 (by decide), by decide⟩,
    ⟨Units.mkOfMulEqOne 2 9 (by decide), by decide⟩⟩

end HalfPlane

section Diagrams

open SurfaceDiagram

/-- The trivial loop in the two presentations of the skein module of the half-plane with two
marked points, by links of the thickened surface (`Skein.MarkedSkeinModule`) and by diagrams on
the surface (`Skein.DiagramSkeinModule`): the class of a trivial framed knot is `-(A² + A⁻²)`
times the class of the empty link, and the class of a round circle is `-(A² + A⁻²)` times the
class of the empty diagram. -/
theorem mk_loopLink_and_mk_circleDiagram (R : Type*) [CommRing R] (A : Rˣ) (a : ℝ) :
    MarkedSkeinModule.mk halfPlaneOrientation R A loopLink =
        -((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
          MarkedSkeinModule.mk halfPlaneOrientation R A (MarkedLink.empty (𝓡∂ 2) markedPair) ∧
      DiagramSkeinModule.mk R A (Circle.circleDiagram markedPair a) =
        -((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
          DiagramSkeinModule.mk R A (Circle.emptyDiagram markedPair) :=
  ⟨mk_loopLink R A, Circle.mk_circleDiagram markedPair R A a⟩

/-- The framing relation in the two presentations, with the same sign: the class of the kink, a
trivial framed knot with one more twist of the framing, is `-A³` times the class of the trivial
framed knot, and the class of the figure-eight diagram marked outside its lobes is `-A³` times
the class of a round circle. -/
theorem mk_kinkLink_and_mk_figureEight (R : Type*) [CommRing R] (A : Rˣ) (a : ℝ) :
    MarkedSkeinModule.mk halfPlaneOrientation R A kinkLink =
        -((A : R) ^ 3 • MarkedSkeinModule.mk halfPlaneOrientation R A loopLink) ∧
      DiagramSkeinModule.mk R A (FigureEight.outer markedPair) =
        -((A : R) ^ 3 • DiagramSkeinModule.mk R A (Circle.circleDiagram markedPair a)) :=
  ⟨(mk_kinkLink R A).2, by rw [FigureEight.mk_outer markedPair R A a, neg_smul]⟩

end Diagrams

section Chirality

/-- **Which smoothing carries `A`.**  Let `A` be a primitive twelfth root of unity of the ring:
`A⁴ - A² + 1 = 0` and `A⁶ ≠ 1`.  For every skein triple `(L₊, L₀, L∞)` of links of the closed
half-plane without marked points, the class of `L₊` in the skein module is not `A⁻¹` times the
class of `L₀` plus `A` times the class of `L∞`, whereas it is `A` times the class of `L₀` plus
`A⁻¹` times the class of `L∞` (`mk_skein`): the skein module at `A` is not the one at `A⁻¹`. -/
theorem mk_ne_swapped (R : Type*) [CommRing R] (A : Rˣ)
    (hA : (A : R) ^ 4 - (A : R) ^ 2 + 1 = 0) (h6 : (A : R) ^ 6 ≠ 1)
    {Lp L0 Li : MarkedLink (𝓡∂ 2) (∅ : Set (EuclideanHalfSpace 2))}
    (h : MarkedLink.IsSkeinTriple halfPlaneOrientation Lp L0 Li) :
    MarkedSkeinModule.mk halfPlaneOrientation R A Lp ≠
      ((A⁻¹ : Rˣ) : R) • MarkedSkeinModule.mk halfPlaneOrientation R A L0 +
        (A : R) • MarkedSkeinModule.mk halfPlaneOrientation R A Li := by
  intro heq
  refine swapped_skeinExpression_notMem_span R A hA h6 h
    ((Submodule.Quotient.mk_eq_zero _).1 ?_)
  rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul,
    Submodule.Quotient.mk_smul, sub_sub, sub_eq_zero]
  exact heq

/-- The hypothesis of `mk_ne_swapped` is met, and there are skein triples to apply it to: the
unit `2` of the field with thirteen elements is a primitive twelfth root of unity, and the kink
of the half-plane without marked points forms a skein triple with its two smoothings.  So over
that field the class of the kink is not `A⁻¹` times the class of its `0`-smoothing plus `A`
times the class of its `∞`-smoothing. -/
theorem mk_kink_ne_swapped_zmod_thirteen :
    ∃ (A : (ZMod 13)ˣ) (Lp L0 Li : MarkedLink (𝓡∂ 2) (∅ : Set (EuclideanHalfSpace 2))),
      MarkedLink.IsSkeinTriple halfPlaneOrientation Lp L0 Li ∧
        MarkedSkeinModule.mk halfPlaneOrientation (ZMod 13) A Lp ≠
          ((A⁻¹ : (ZMod 13)ˣ) : ZMod 13) •
              MarkedSkeinModule.mk halfPlaneOrientation (ZMod 13) A L0 +
            (A : ZMod 13) • MarkedSkeinModule.mk halfPlaneOrientation (ZMod 13) A Li := by
  have h : MarkedLink.IsSkeinTriple halfPlaneOrientation
      (⟨_, isMarkedLink_image_halfPlaneBall ∅ Kink.kink⟩ : MarkedLink (𝓡∂ 2) ∅)
      ⟨_, isMarkedLink_image_halfPlaneBall ∅ Kink.kinkZero⟩
      ⟨_, isMarkedLink_image_halfPlaneBall ∅ Kink.kinkInfty⟩ :=
    isSkeinTriple_image_halfPlaneBall Kink.isSkeinTriple_kink rfl rfl rfl
  exact ⟨Units.mkOfMulEqOne 2 7 (by decide), _, _, _, h,
    mk_ne_swapped (ZMod 13) _ (by decide) (by decide) h⟩

end Chirality

section Values

/-- On the half-plane, with any marked points and at every unit `A`, there is a linear functional
with value `1` on the empty link and `0` on the links which meet the boundary (it is made from
the Kauffman bracket of the closed links). -/
theorem exists_bracketFunctional (B : Set (EuclideanHalfSpace 2)) (R : Type*) [CommRing R]
    (A : Rˣ) :
    ∃ ε : MarkedSkeinModule halfPlaneOrientation B R A →ₗ[R] R, ε 1 = 1 ∧
      (∀ L : MarkedLink (𝓡∂ 2) B,
        (L.1 ∩ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (EuclideanHalfSpace 2 × ℝ)).Nonempty →
          ε (MarkedSkeinModule.mk halfPlaneOrientation R A L) = 0) := by
  obtain ⟨β, hβ⟩ := exists_functional_mk_empty R A
  obtain ⟨ρ, hρ, hρ0⟩ := MarkedSkeinModule.exists_retraction halfPlaneOrientation R A B
  refine ⟨β ∘ₗ ρ, ?_, fun L hL => ?_⟩
  · rw [one_eq_mk, LinearMap.comp_apply, hρ (MarkedLink.empty (𝓡∂ 2) B) ∅ rfl]
    exact hβ
  · rw [LinearMap.comp_apply, hρ0 L hL, map_zero]

/-- On the half-plane the ground ring embeds as the multiples of the empty link, for every set of
marked points and every unit `A`: the skein module is never zero over a nontrivial ring. -/
theorem smul_one_injective (B : Set (EuclideanHalfSpace 2)) (R : Type*) [CommRing R] (A : Rˣ) :
    Function.Injective fun r : R => r • (1 : MarkedSkeinModule halfPlaneOrientation B R A) := by
  obtain ⟨ε, hε, -⟩ := exists_bracketFunctional B R A
  intro r s h
  have h' := congrArg ε h
  simp only [map_smul, hε, smul_eq_mul, mul_one] at h'
  exact h'

/-- Over the integers at `A = 1` the kink is `2` and the trivial framed knot is `-2`: the framing
is seen, and neither class is zero. -/
theorem mk_kinkLink_ne_mk_loopLink_int :
    MarkedSkeinModule.mk halfPlaneOrientation ℤ 1 kinkLink ≠
        MarkedSkeinModule.mk halfPlaneOrientation ℤ 1 loopLink ∧
      MarkedSkeinModule.mk halfPlaneOrientation ℤ 1 kinkLink ≠ 0 := by
  rw [(mk_kinkLink ℤ 1).1, mk_loopLink]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := smul_one_injective markedPair ℤ 1 h
    simp at this
  · have := smul_one_injective markedPair ℤ 1 (h.trans (zero_smul ℤ _).symm)
    simp at this

/-- Ends over marked points are ordered by height, and in a product every point of the first
factor lies below every point of the second, those over the marked points included. -/
theorem stack_heights {B : Set (EuclideanHalfSpace 2)} (L₁ L₂ : MarkedLink (𝓡∂ 2) B) :
    (∀ q ∈ (L₁.stack L₂).1, q.2 ≠ 0) ∧
      {q ∈ (L₁.stack L₂).1 | q.2 < 0} = Prod.map id Height.down '' L₁.1 ∧
      {q ∈ (L₁.stack L₂).1 | 0 < q.2} = Prod.map id Height.up '' L₂.1 := by
  have hd : ∀ q ∈ Prod.map id Height.down '' L₁.1, q.2 < 0 := by
    rintro _ ⟨p, -, rfl⟩
    exact neg_lt_zero.2 (Real.exp_pos _)
  have hu : ∀ q ∈ Prod.map id Height.up '' L₂.1, 0 < q.2 := by
    rintro _ ⟨p, -, rfl⟩
    exact Real.exp_pos _
  refine ⟨?_, Set.ext fun q => ⟨?_, fun h => ⟨Or.inr h, hd q h⟩⟩,
    Set.ext fun q => ⟨?_, fun h => ⟨Or.inl h, hu q h⟩⟩⟩
  · rintro q (h | h)
    · exact (hu q h).ne'
    · exact (hd q h).ne
  · rintro ⟨h | h, hq⟩
    · exact absurd hq (hu q h).le.not_gt
    · exact h
  · rintro ⟨h | h, hq⟩
    · exact h
    · exact absurd hq (hd q h).le.not_gt

/-- The variable of the Laurent polynomials, a unit. -/
noncomputable def laurentA : (LaurentPolynomial ℤ)ˣ where
  val := LaurentPolynomial.T 1
  inv := LaurentPolynomial.T (-1)
  val_inv := by rw [← LaurentPolynomial.T_add]; simp
  inv_val := by rw [← LaurentPolynomial.T_add]; simp

/-- At the generic parameter, the variable of `ℤ[A, A⁻¹]`, the kink and the trivial framed knot
have different classes. -/
theorem mk_kinkLink_ne_mk_loopLink_laurent :
    MarkedSkeinModule.mk halfPlaneOrientation (LaurentPolynomial ℤ) laurentA kinkLink ≠
      MarkedSkeinModule.mk halfPlaneOrientation (LaurentPolynomial ℤ) laurentA loopLink := by
  rw [(mk_kinkLink _ _).1, mk_loopLink]
  intro h
  have h' := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℤ) 1)
    (smul_one_injective markedPair (LaurentPolynomial ℤ) _ h)
  simp [laurentA] at h'

/-- Over the integers modulo `3` at `A = 1`, a crossing is the sum of its two smoothings, and
not its negative. -/
theorem mk_skein_zmod_three {Lp L0 Li : MarkedLink (𝓡∂ 2) (∅ : Set (EuclideanHalfSpace 2))}
    (h : MarkedLink.IsSkeinTriple halfPlaneOrientation Lp L0 Li) :
    MarkedSkeinModule.mk halfPlaneOrientation (ZMod 3) 1 Lp =
      MarkedSkeinModule.mk halfPlaneOrientation (ZMod 3) 1 L0 +
        MarkedSkeinModule.mk halfPlaneOrientation (ZMod 3) 1 Li := by
  rw [mk_skein _ _ _ h, inv_one, Units.val_one, one_smul, one_smul]

/-- **The plane.**  Without marked points the skein algebra of the plane, which is the skein
module of `ℝ³`, is the ground ring, free on the empty link, for every ring and every unit `A`. -/
theorem exists_algEquiv_plane (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ (o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ)
      (e : MarkedSkeinModule o (∅ : Set ℂ) R A ≃ₐ[R] R),
      e (MarkedSkeinModule.mk o R A (MarkedLink.empty 𝓘(ℝ, ℂ) ∅)) = 1 := by
  obtain ⟨o, ho⟩ := ComplexPlane.exists_orientation_preserves
  obtain ⟨E, -⟩ := exists_algEquiv_skeinAlgebra o R A
  have hbij : Function.Bijective (ComplexPlane.bracketHom (o := o) A ho) := by
    refine ⟨fun x y h => ?_, fun r => ⟨r • 1, by simp⟩⟩
    rw [ComplexPlane.eq_bracketHom_smul_one A ho x, ComplexPlane.eq_bracketHom_smul_one A ho y, h]
  exact ⟨o, E.trans ((AlgEquiv.ofBijective _ hbij).op.trans (AlgEquiv.toOpposite R R).symm),
    map_one _⟩

open Polynomial in
/-- **The annulus.**  Without marked points the skein algebra of the annulus is the polynomial
ring over the ground ring in the class of the core: the `k` parallel copies of the core go to
the `k`-th power of the variable, and there is a link of `k` parallel copies for every `k`. -/
theorem exists_algEquiv_annulus (R : Type*) [CommRing R] (A : Rˣ) :
    (∀ k : ℕ, ∃ L : MarkedLink ((𝓡 1).prod 𝓘(ℝ, ℝ)) (∅ : Set (Circle × ℝ)),
      L.1 = (range fun a : Circle => (a, (0 : ℝ))) ×ˢ parallelStrip k) ∧
    ∃ e : MarkedSkeinModule annulusOrientation (∅ : Set (Circle × ℝ)) R A ≃ₐ[R] R[X],
      ∀ (k : ℕ) (L : MarkedLink ((𝓡 1).prod 𝓘(ℝ, ℝ)) (∅ : Set (Circle × ℝ))),
        L.1 = (range fun a : Circle => (a, (0 : ℝ))) ×ˢ parallelStrip k →
          e (MarkedSkeinModule.mk annulusOrientation R A L) = X ^ k := by
  refine ⟨fun k => ?_, ?_⟩
  · obtain ⟨K, hK⟩ := exists_framedLink_prod_parallelStrip contMDiff_annulusCoreParam
      periodic_annulusCoreParam mfderiv_annulusCoreParam_ne_zero (fun t t' e => annulusCoreParam_eq e)
      (fun _ => BoundarylessManifold.isInteriorPoint) k
    exact ⟨⟨_, K.isMarkedLink⟩, hK.trans (by rw [range_annulusCoreParam])⟩
  obtain ⟨E, hE⟩ := exists_algEquiv_skeinAlgebra annulusOrientation R A
  set g := AlgEquiv.ofBijective _ (bijective_aeval_annulus_core R A) with hg
  refine ⟨E.trans (g.symm.op.trans (AlgEquiv.toOpposite R R[X]).symm), fun k L hL => ?_⟩
  have hc := curveClass_annulus_core_pow R A k (L := L.toFramedLink)
    (by rw [range_annulusCoreParam]; exact hL)
  rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, hE L L.toFramedLink rfl, ← hc]
  show g.symm _ = X ^ k
  rw [AlgEquiv.symm_apply_eq, hg, AlgEquiv.ofBijective_apply, aeval_X_pow]
  rfl

theorem secondCountableTopology_halfPlane : SecondCountableTopology (EuclideanHalfSpace 2) :=
  inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})

attribute [local instance] secondCountableTopology_halfPlane

/-- **An instance of the source's kind.**  The half-plane with the two marked points is a marked
surface, and the module of this surface is the one of the values above. -/
theorem exists_markedSurface :
    ∃ S : MarkedSurface (EuclideanHalfSpace 2) markedPair, S.orientation = halfPlaneOrientation ∧
      Function.Injective fun r : ℤ => r • (1 : MarkedSkeinModule S.orientation markedPair ℤ 1) :=
  ⟨⟨halfPlaneOrientation, (Set.finite_singleton _).insert _, by
    intro b hb
    simp only [markedPair, mem_insert_iff, mem_singleton_iff] at hb
    rcases hb with rfl | rfl <;> exact pt_mem_boundary_iff.2 le_rfl⟩, rfl,
    smul_one_injective markedPair ℤ 1⟩

/-- A band with ends is not killed: over the field with seven elements at `A = 3`, the class of
the semicircular band from one marked point of the half-plane to the other is not zero. -/
theorem mk_arcBand_ne_zero_zmod_seven (A : (ZMod 7)ˣ)
    (hA : (A : ZMod 7) + ((A⁻¹ : (ZMod 7)ˣ) : ZMod 7) = 1) (z : ℝ)
    (h : IsMarkedLink (𝓡∂ 2) markedPair ((arcBand 1 fun _ => z) '' bandRect)) :
    MarkedSkeinModule.mk halfPlaneOrientation (ZMod 7) A ⟨_, h⟩ ≠ 0 :=
  haveI : Fact (1 < 7) := ⟨by norm_num⟩
  mk_ne_zero halfPlaneOrientation (ZMod 7) A hA _

end Values

section Order

/-- **The first factor is the lower one.**  In the thickened half-plane with three marked points,
where the classes of links are free, the product of two bands ending over one marked point is
the stack with the first band below, and is not the product in the other order. -/
theorem mk_thickBand_mul_ne
    (o : Manifold.Orientation ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ)) (R : Type*)
    [CommRing R] [Nontrivial R] (A : Rˣ) {z₁ z₂ : ℝ}
    (L₁ L₂ : MarkedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) thickMarkedThree)
    (h₁ : L₁.1 = thickBand 1 z₁ '' bandRect) (h₂ : L₂.1 = thickBand (3 / 2) z₂ '' bandRect) :
    MarkedSkeinModule.mk o R A L₁ * MarkedSkeinModule.mk o R A L₂ ≠
      MarkedSkeinModule.mk o R A (L₂.stack L₁) := by
  rw [mk_mul_mk]
  exact MarkedSkeinModule.mk_stack_ne_of_thickBand o R A L₁ L₂ h₁ h₂

end Order

end Skein.MarkedSkeinSanity
