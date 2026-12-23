/-
Tests for the classes of links in the skein algebras of a marked surface.
-/
import Canon.Published2.MarkedSkein.ClassHom
import Canon.Skein.MarkedSkeinModule.Sanity
import Canon.Skein.MullerAlgebra.Sanity
import Canon.Lemmas.Skein.PictureNonempty

/-!
# Tests for `Published2.MarkedSkein.linkClass` and `Published2.MarkedSkein.tangleClass`

For each of the two homomorphisms:

* on the isotopy class of a link it is the class of the link in the skein algebra
  (`Skein.MarkedSkeinModule.mk`, `Skein.MullerSkein.mk`), the product of two values is the value
  on the stack, in the order of the source, and the empty link has the value `1`;
* the values satisfy the relations of the skein algebra and span it, and every other homomorphism
  to the multiplicative monoid of an algebra which satisfies the relations factors in exactly one
  way through a homomorphism of algebras: the universal property of the skein algebra.

Values in the half-plane with two or three marked points:

* the closed band which bounds a disc has the value `-(A² + A⁻²)`; over the field with seven
  elements at `A = 3` this is `1`, so `linkClass` is not injective, while the semicircular band
  does not have the value `0`;
* a contractible arc has the value `0` under `tangleClass`, the U-turn does not;
* for two arcs with a common end the order of the factors matters.
-/

namespace Published2.MarkedSkein.ClassHomSanity

open scoped Manifold ContDiff
open Set Skein

/-- A linear map between algebras which restricts to a homomorphism of monoids on the image of a
monoid that spans is a homomorphism of algebras, and it is the only one with these values. -/
theorem existsUnique_algHom_of_span {R S T : Type*} [CommRing R] [Ring S] [Algebra R S] [Ring T]
    [Algebra R T] {M : Type*} [Monoid M] (g : M →* S) (hg : Submodule.span R (range g) = ⊤)
    (f : M →* T) (φ : S →ₗ[R] T) (hφ : ∀ m, φ (g m) = f m) :
    ∃! ψ : S →ₐ[R] T, ∀ m, ψ (g m) = f m := by
  have h : (LinearMap.mul R S).compr₂ φ = (LinearMap.mul R T).compl₁₂ φ φ := by
    refine LinearMap.ext_on hg ?_
    rintro _ ⟨a, rfl⟩
    refine LinearMap.ext_on hg ?_
    rintro _ ⟨b, rfl⟩
    change φ (g a * g b) = φ (g a) * φ (g b)
    rw [← map_mul, hφ, hφ, hφ, map_mul]
  refine ⟨AlgHom.ofLinearMap φ (by rw [← map_one g, hφ, map_one])
    fun x y => LinearMap.congr_fun₂ h x y, hφ, fun ψ hψ => AlgHom.toLinearMap_injective ?_⟩
  refine LinearMap.ext_on hg ?_
  rintro _ ⟨a, rfl⟩
  exact (hψ a).trans (hφ a).symm

section Links

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F] {B : Set F} (o : Manifold.Orientation I F)
  (R : Type*) [CommRing R] (A : Rˣ)

/-- On the isotopy class of a link the homomorphism is the class of the link in the skein
algebra. -/
theorem linkClass_mk (L : MarkedLink I B) :
    linkClass o B R A (MarkedLinkClass.mk L) = MarkedSkeinModule.mk o R A L :=
  rfl

/-- The empty link has the value `1`, and the product of the values of two links is the value of
the link made of the first, moved to the negative heights, and the second, moved to the positive
heights. -/
theorem linkClass_mul (L₁ L₂ L : MarkedLink I B)
    (h : L.1 = Prod.map id Real.exp '' L₂.1 ∪
      Prod.map id (fun t : ℝ => -Real.exp (-t)) '' L₁.1) :
    linkClass o B R A (MarkedLinkClass.mk (MarkedLink.empty I B)) = 1 ∧
      linkClass o B R A (MarkedLinkClass.mk L₁) * linkClass o B R A (MarkedLinkClass.mk L₂) =
        linkClass o B R A (MarkedLinkClass.mk L) := by
  obtain rfl : L = L₁.stack L₂ := Subtype.ext h
  exact ⟨rfl, MarkedSkeinSanity.mk_mul_mk o R A L₁ L₂⟩

/-- The values satisfy the two Kauffman bracket relations, and they span the skein algebra. -/
theorem linkClass_relations :
    (∀ Lp L0 Li : MarkedLink I B, MarkedLink.IsSkeinTriple o Lp L0 Li →
      linkClass o B R A (MarkedLinkClass.mk Lp) =
        (A : R) • linkClass o B R A (MarkedLinkClass.mk L0) +
          ((A⁻¹ : Rˣ) : R) • linkClass o B R A (MarkedLinkClass.mk Li)) ∧
    (∀ L L' : MarkedLink I B, MarkedLink.IsTrivialUnion o L L' →
      linkClass o B R A (MarkedLinkClass.mk L') =
        -((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
          linkClass o B R A (MarkedLinkClass.mk L)) ∧
    Submodule.span R (range (linkClass o B R A)) = ⊤ :=
  ⟨fun _ _ _ h => MarkedSkeinSanity.mk_skein o R A h,
    fun _ _ h => MarkedSkeinSanity.mk_trivialUnion o R A h,
    RelatorAlgebra.span_range_mk_single _⟩

/-- **The universal property of the skein algebra.**  Every homomorphism from the monoid of links
to the multiplicative monoid of an algebra which satisfies the Kauffman bracket relations factors
in exactly one way through the skein algebra. -/
theorem existsUnique_algHom_linkClass {S : Type*} [Ring S] [Algebra R S]
    (f : MarkedLinkClass I B →* S)
    (hskein : ∀ Lp L0 Li : MarkedLink I B, MarkedLink.IsSkeinTriple o Lp L0 Li →
      f (MarkedLinkClass.mk Lp) = (A : R) • f (MarkedLinkClass.mk L0) +
        ((A⁻¹ : Rˣ) : R) • f (MarkedLinkClass.mk Li))
    (htriv : ∀ L L' : MarkedLink I B, MarkedLink.IsTrivialUnion o L L' →
      f (MarkedLinkClass.mk L') = -((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
        f (MarkedLinkClass.mk L)) :
    ∃! φ : MarkedSkeinModule o B R A →ₐ[R] S, ∀ c, φ (linkClass o B R A c) = f c := by
  obtain ⟨φ, hφ, -⟩ := MarkedSkeinSanity.existsUnique_lift o R A
    (fun L => f (MarkedLinkClass.mk L)) (fun L L' h => congrArg f (Quot.sound h)) hskein htriv
  refine existsUnique_algHom_of_span (linkClass o B R A) (RelatorAlgebra.span_range_mk_single _)
    f φ fun c => ?_
  obtain ⟨L, rfl⟩ := MarkedLinkClass.mk_surjective c
  exact hφ L

end Links

section LinksOfHalfPlane

open MarkedSkeinSanity
open HalfPlaneBand (markedPair halfPlaneBall isOrientedBall_halfPlaneBall)

/-- A closed band that bounds a disc in the half-plane with two marked points, given in
coordinates (`Skein.MarkedSkeinSanity.loop`), has the value `-(A² + A⁻²)`. -/
theorem linkClass_loop (R : Type*) [CommRing R] (A : Rˣ) :
    linkClass HalfPlaneBand.halfPlaneOrientation markedPair R A (MarkedLinkClass.mk loopLink) =
      -((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • 1 :=
  mk_loopLink R A

/-- Over the field with seven elements at `A = 3`, the closed band that bounds a disc has the
value `1` of the empty link, to which it is not isotopic: the homomorphism is not injective.  The
semicircular band from one marked point to the other does not have the value `0`. -/
theorem linkClass_zmod_seven (A : (ZMod 7)ˣ) (hA : (A : ZMod 7) = 3) :
    ¬ Function.Injective (linkClass HalfPlaneBand.halfPlaneOrientation markedPair (ZMod 7) A) ∧
      linkClass HalfPlaneBand.halfPlaneOrientation markedPair (ZMod 7) A (MarkedLinkClass.mk (arcLink 0)) ≠ 0 := by
  have : Fact (1 < 7) := ⟨by norm_num⟩
  obtain rfl : A = Units.mkOfMulEqOne 3 5 (by decide) := Units.ext hA
  refine ⟨fun h => ?_, mk_ne_zero _ _ _ (by decide) _⟩
  have h1 := linkClass_loop (ZMod 7) (Units.mkOfMulEqOne 3 5 (by decide))
  rw [show (-(((Units.mkOfMulEqOne 3 5 (by decide) : (ZMod 7)ˣ) : ZMod 7) *
      ((Units.mkOfMulEqOne 3 5 (by decide) : (ZMod 7)ˣ) : ZMod 7) +
      (((Units.mkOfMulEqOne 3 5 (by decide) : (ZMod 7)ˣ)⁻¹ : (ZMod 7)ˣ) : ZMod 7) *
      (((Units.mkOfMulEqOne 3 5 (by decide) : (ZMod 7)ˣ)⁻¹ : (ZMod 7)ˣ) : ZMod 7)) : ZMod 7) = 1
      by decide, one_smul, ← map_one (linkClass HalfPlaneBand.halfPlaneOrientation markedPair (ZMod 7) _)] at h1
  have h2 : loop = ∅ := (MarkedLinkClass.mk_eq_one_iff _).1 (h h1)
  rw [loop_eq, image_eq_empty] at h2
  exact standardAnnulus_nonempty.ne_empty h2

/-- When `A⁴ = -1` over the field with seventeen elements, a trivial framed knot has the value
`0`. -/
theorem linkClass_trivialKnot_eq_zero (A : (ZMod 17)ˣ) (hA : (A : ZMod 17) ^ 4 = -1)
    (h : IsMarkedLink (𝓡∂ 2) markedPair (halfPlaneBall '' standardAnnulus)) :
    linkClass HalfPlaneBand.halfPlaneOrientation markedPair (ZMod 17) A (MarkedLinkClass.mk ⟨_, h⟩) = 0 := by
  have hz : (A : ZMod 17) * (A : ZMod 17) +
      ((A⁻¹ : (ZMod 17)ˣ) : ZMod 17) * ((A⁻¹ : (ZMod 17)ˣ) : ZMod 17) = 0 := by
    have hinv : (A : ZMod 17) * ((A⁻¹ : (ZMod 17)ˣ) : ZMod 17) = 1 := by simp
    linear_combination (((A⁻¹ : (ZMod 17)ˣ) : ZMod 17) * ((A⁻¹ : (ZMod 17)ˣ) : ZMod 17)) * hA +
      (-((A : ZMod 17) * (A : ZMod 17)) * (1 + (A : ZMod 17) * ((A⁻¹ : (ZMod 17)ˣ) : ZMod 17))) *
        hinv
  have h1 := linkClass_loop (ZMod 17) A
  rw [hz, neg_zero, zero_smul] at h1
  rwa [show loopLink = ⟨_, h⟩ from Subtype.ext loop_eq] at h1

/-- **Which smoothing carries `A`.**  Let `A` be a primitive twelfth root of unity.  For no skein
triple of links of the half-plane without marked points is the value on `L₊` equal to `A⁻¹` times
the value on `L₀` plus `A` times the value on `L∞`. -/
theorem linkClass_ne_swapped (R : Type*) [CommRing R] (A : Rˣ)
    (hA : (A : R) ^ 4 - (A : R) ^ 2 + 1 = 0) (h6 : (A : R) ^ 6 ≠ 1)
    {Lp L0 Li : MarkedLink (𝓡∂ 2) (∅ : Set (EuclideanHalfSpace 2))}
    (h : MarkedLink.IsSkeinTriple HalfPlaneBand.halfPlaneOrientation Lp L0 Li) :
    linkClass HalfPlaneBand.halfPlaneOrientation ∅ R A (MarkedLinkClass.mk Lp) ≠
      ((A⁻¹ : Rˣ) : R) •
          linkClass HalfPlaneBand.halfPlaneOrientation ∅ R A (MarkedLinkClass.mk L0) +
        (A : R) • linkClass HalfPlaneBand.halfPlaneOrientation ∅ R A (MarkedLinkClass.mk Li) :=
  mk_ne_swapped R A hA h6 h

end LinksOfHalfPlane

section Tangles

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] (o : Manifold.Orientation I S) (P : Set S)
  (R : Type*) [CommRing R] (q : Rˣ)

/-- On the isotopy class of a tangle the homomorphism is the class of the tangle in Muller's skein
algebra. -/
theorem tangleClass_mk (T : MarkedTangle I P) :
    tangleClass o P R q (Quot.mk _ T) = MullerSkein.mk o P R q T :=
  rfl

/-- The empty tangle has the value `1`.  If every point of the tangle `T₁` is higher than every
point of the tangle `T₂`, then the product of their values is the value of their union. -/
theorem tangleClass_mul (T₁ T₂ T : MarkedTangle I P)
    (h : ∀ p ∈ T₁.1.1, ∀ p' ∈ T₂.1.1, p'.2 < p.2) (hT : T.1.1 = T₁.1.1 ∪ T₂.1.1)
    (hT' : ∀ l, T.1.2 l = T₁.1.2 l ∪ T₂.1.2 l) :
    tangleClass o P R q (Quot.mk _ (StatedTangle.empty I P Unit)) = 1 ∧
      tangleClass o P R q (Quot.mk _ T₁) * tangleClass o P R q (Quot.mk _ T₂) =
        tangleClass o P R q (Quot.mk _ T) :=
  ⟨rfl, MullerAlgebraSanity.mul_mk_mk_of_lt o P R q T₁ T₂ T h hT hT'⟩

/-- The values satisfy the three relations of Muller's skein algebra, and they span it. -/
theorem tangleClass_relations :
    (∀ Tp T0 Ti : MarkedTangle I P, StatedTangle.IsSkeinTriple o Tp T0 Ti →
      tangleClass o P R q (Quot.mk _ Tp) =
        (q : R) • tangleClass o P R q (Quot.mk _ T0) +
          ((q⁻¹ : Rˣ) : R) • tangleClass o P R q (Quot.mk _ Ti)) ∧
    (∀ T T' : MarkedTangle I P, StatedTangle.IsTrivialLoopUnion o T T' →
      tangleClass o P R q (Quot.mk _ T') =
        -(((q : R) * (q : R) + ((q⁻¹ : Rˣ) : R) * ((q⁻¹ : Rˣ) : R)) •
          tangleClass o P R q (Quot.mk _ T))) ∧
    (∀ T T' : MarkedTangle I P, StatedTangle.IsContractibleArcUnion T T' →
      tangleClass o P R q (Quot.mk _ T') = 0) ∧
    Submodule.span R (range (tangleClass o P R q)) = ⊤ :=
  ⟨fun _ _ _ h => MullerSkein.mk_skein o P R q h, fun _ _ h => MullerSkein.mk_trivialLoop o P R q h,
    fun _ _ h => MullerSkein.mk_contractibleArc o P R q h, RelatorAlgebra.span_range_mk_single _⟩

/-- **The universal property of Muller's skein algebra.**  Every homomorphism from the monoid of
tangles to the multiplicative monoid of an algebra which satisfies the three relations factors in
exactly one way through the skein algebra. -/
theorem existsUnique_algHom_tangleClass {A : Type*} [Ring A] [Algebra R A]
    (f : StatedTangle.Class I P Unit →* A)
    (hskein : ∀ Tp T0 Ti : MarkedTangle I P, StatedTangle.IsSkeinTriple o Tp T0 Ti →
      f (Quot.mk _ Tp) = (q : R) • f (Quot.mk _ T0) + ((q⁻¹ : Rˣ) : R) • f (Quot.mk _ Ti))
    (hloop : ∀ T T' : MarkedTangle I P, StatedTangle.IsTrivialLoopUnion o T T' →
      f (Quot.mk _ T') = -(((q : R) * (q : R) + ((q⁻¹ : Rˣ) : R) * ((q⁻¹ : Rˣ) : R)) •
        f (Quot.mk _ T)))
    (harc : ∀ T T' : MarkedTangle I P, StatedTangle.IsContractibleArcUnion T T' →
      f (Quot.mk _ T') = 0) :
    ∃! φ : MullerSkein o P R q →ₐ[R] A, ∀ c, φ (tangleClass o P R q c) = f c := by
  obtain ⟨φ, hφ⟩ := MullerSkein.exists_lift o P R q (fun T => f (Quot.mk _ T))
    (fun T T' h => congrArg f (Quot.sound h)) hskein hloop harc
  refine existsUnique_algHom_of_span (tangleClass o P R q) (RelatorAlgebra.span_range_mk_single _)
    f φ fun c => ?_
  induction c using Quot.ind with | _ T => exact hφ T

end Tangles

section TanglesOfHalfPlane

open MullerAlgebraSanity

/-- The teardrop, an arc from the marked point `(0, 0)` of the half-plane to itself which bounds
a disc, has the value `0` over every ring. -/
theorem tangleClass_teardrop (R : Type) [CommRing R] (q : Rˣ) :
    tangleClass Skein.halfPlaneOrientation MarkedHalfPlane.marks R q
      (Quot.mk _ MarkedHalfPlane.teardrop) = 0 :=
  MullerSkein.mk_contractibleArc _ _ R q MarkedHalfPlane.exists_teardrop_disc

/-- The U-turn from the marked point `(0, 0)` of the half-plane to the marked point `(0, 1)` does
not have the value `0` over the integers modulo `3` at `q = -1`. -/
theorem exists_tangleClass_ne_zero :
    ∃ U : MarkedTangle (𝓡∂ 2) marks,
      U.1.1 = archBand (fun t => t) (fun t => 0 + (2 - 0) * t) (1 / 2) ∧
      tangleClass Skein.halfPlaneOrientation marks (ZMod 3) (-1) (Quot.mk _ U) ≠ 0 := by
  obtain ⟨U, hU, hU'⟩ := exists_mk_uTurn_mul_one_ne_zero_zmod.2
  refine ⟨U, hU, fun h => hU' ?_⟩
  rw [tangleClass_mk] at h
  rw [h, map_zero, LinearMap.zero_apply]

open HalfPlaneBand HalfPlaneCrossing in
/-- In the half-plane the product of the values of the near arc, from `(0, -8)` to `(0, 9)`, and of
the far arc, from `(0, -10)` to `(0, 9)`, is `q` times their product in the other order. -/
theorem tangleClass_nearArc_mul_farArc {Z : Set (EuclideanHalfSpace 2)}
    (hZ : pt 0 (-8) ∈ Z ∧ pt 0 9 ∈ Z ∧ pt 0 (-10) ∈ Z ∧ pt 0 9 ∈ Z)
    (hZc : ((fun y : EuclideanHalfSpace 2 => y.val 1) '' Z).Countable) (R : Type*) [CommRing R]
    (q : Rˣ) :
    tangleClass Skein.halfPlaneOrientation Z R q (Quot.mk _ (nearArc hZ)) *
        tangleClass Skein.halfPlaneOrientation Z R q (Quot.mk _ (farArc hZ)) =
      (q : R) • (tangleClass Skein.halfPlaneOrientation Z R q (Quot.mk _ (farArc hZ)) *
        tangleClass Skein.halfPlaneOrientation Z R q (Quot.mk _ (nearArc hZ))) :=
  mk_nearArc_mul_mk_farArc hZ hZc R q

open HalfPlaneBand HalfPlaneCrossing in
/-- The order of the factors matters: over the integers modulo `3` at `q = -1` the two products
are different. -/
theorem tangleClass_nearArc_mul_farArc_ne {Z : Set (EuclideanHalfSpace 2)}
    (hZ : pt 0 (-8) ∈ Z ∧ pt 0 9 ∈ Z ∧ pt 0 (-10) ∈ Z ∧ pt 0 9 ∈ Z)
    (hZc : ((fun y : EuclideanHalfSpace 2 => y.val 1) '' Z).Countable)
    (hZ0 : ∀ y ∈ Z, y.val 0 = 0) :
    tangleClass Skein.halfPlaneOrientation Z (ZMod 3) (-1) (Quot.mk _ (nearArc hZ)) *
        tangleClass Skein.halfPlaneOrientation Z (ZMod 3) (-1) (Quot.mk _ (farArc hZ)) ≠
      tangleClass Skein.halfPlaneOrientation Z (ZMod 3) (-1) (Quot.mk _ (farArc hZ)) *
        tangleClass Skein.halfPlaneOrientation Z (ZMod 3) (-1) (Quot.mk _ (nearArc hZ)) :=
  fun h => mk_stack_nearArc_farArc_ne hZ hZc hZ0 Skein.halfPlaneOrientation (by decide) (by decide)
    ((MullerSkein.mk_mul_mk _ _ _ _ _ _).symm.trans (h.trans (MullerSkein.mk_mul_mk _ _ _ _ _ _)))

/-- The order of the factors matters: in the half-plane with three marked points there are two
arcs with a common end whose classes commute up to the factor `q` only. -/
theorem exists_tangleClass_mul_ne :
    ∃ A B : MarkedTangle (𝓡∂ 2) threeMarks, A.1.1 = nearRibbon ∧ B.1.1 = farRibbon ∧
      tangleClass Skein.halfPlaneOrientation threeMarks (ZMod 3) (-1) (Quot.mk _ A) *
          tangleClass Skein.halfPlaneOrientation threeMarks (ZMod 3) (-1) (Quot.mk _ B) ≠
        tangleClass Skein.halfPlaneOrientation threeMarks (ZMod 3) (-1) (Quot.mk _ B) *
          tangleClass Skein.halfPlaneOrientation threeMarks (ZMod 3) (-1) (Quot.mk _ A) :=
  exists_mul_mk_ne_mul_mk_swap

end TanglesOfHalfPlane

end Published2.MarkedSkein.ClassHomSanity
