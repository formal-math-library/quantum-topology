/-
Tests for the product of the skein module under disjoint union.
-/
import Canon.Skein.UnionProduct
import Canon.Skein.UnionAlgebra.Sanity

/-!
# Tests for `Skein.SkeinModule.IsUnionProduct`

* Laws: a bilinear map is the product under disjoint union exactly when it is commutative and
  associative, the class of the empty link is its unit, and the product of the classes of two
  disjoint framed links is the class of their union.  Every isomorphism which makes the skein
  module an algebra under disjoint union (`Skein.SkeinModule.IsUnionAlgebra`) carries the
  product of the algebra back to such a map.
* The skein algebra of `ℝ³` at `A = -1`: there is exactly one product under disjoint union, the
  product of two links with `k` and `k'` components, knotted and linked in any way, is
  `(-2) ^ (k + k')` times the empty link, and the product of a trivial knot with itself is four
  times the empty link, which is not the knot: the rule for unions holds for disjoint links
  only.
* Thickened surfaces: a product under disjoint union is the stacking product of the skein
  algebra of the surface.
* Failing cases: the plane has no product under disjoint union; the zero map and the opposite of
  a product under disjoint union are not products under disjoint union; on the real line, whose
  only link is the empty one, a bilinear map is the product exactly when the square of the empty
  link is the empty link.
-/

namespace Skein.UnionProductSanity

open scoped Manifold ContDiff
open Skein.UnionAlgebraSanity

universe uM uR

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type uM} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {R : Type uR} [CommRing R] {A : Rˣ}

/-! ### The laws of the product -/

/-- **The laws.**  A bilinear map `μ` on the skein module is the product under disjoint union if
and only if it is commutative and associative, the class of the empty link is a unit, and the
product of the classes of two disjoint framed links is the class of their union. -/
theorem isUnionProduct_iff [T2Space M]
    (μ : SkeinModule o R A →ₗ[R] SkeinModule o R A →ₗ[R] SkeinModule o R A) :
    SkeinModule.IsUnionProduct μ ↔
      (∀ x y, μ x y = μ y x) ∧ (∀ x y z, μ (μ x y) z = μ x (μ y z)) ∧
      (∀ x, μ (SkeinModule.mk o R A ∅) x = x) ∧
      ∀ L L' L'' : FramedLink I M, Disjoint (L : Set M) (L' : Set M) →
        (L'' : Set M) = (L : Set M) ∪ (L' : Set M) →
        μ (SkeinModule.mk o R A L) (SkeinModule.mk o R A L') = SkeinModule.mk o R A L'' := by
  constructor
  · rintro ⟨V, _, _, e, he, hμ⟩
    have he1 : e (SkeinModule.mk o R A ∅) = 1 := he.1
    have he2 : ∀ L L' L'' : FramedLink I M, Disjoint (L : Set M) (L' : Set M) →
        (L'' : Set M) = (L : Set M) ∪ (L' : Set M) →
        e (SkeinModule.mk o R A L'') =
          e (SkeinModule.mk o R A L) * e (SkeinModule.mk o R A L') := he.2
    refine ⟨fun x y => e.injective ?_, fun x y z => e.injective ?_, fun x => e.injective ?_,
      fun L L' L'' hd hu => e.injective ?_⟩
    · rw [hμ, hμ, mul_comm]
    · rw [hμ, hμ, hμ, hμ, mul_assoc]
    · rw [hμ, he1, one_mul]
    · rw [hμ, he2 L L' L'' hd hu]
  · rintro ⟨hcomm, hassoc, hone, hunion⟩
    obtain ⟨W, _, _, e, he, hμ⟩ := exists_isUnionAlgebra_of_mul μ hcomm hassoc hone hunion
    exact ⟨W, _, _, e, he, hμ⟩

/-- **The product of two disjoint links is their union.** -/
theorem isUnionProduct_mk_mk [T2Space M]
    {μ : SkeinModule o R A →ₗ[R] SkeinModule o R A →ₗ[R] SkeinModule o R A}
    (h : SkeinModule.IsUnionProduct μ) {L L' L'' : FramedLink I M}
    (hd : Disjoint (L : Set M) (L' : Set M)) (hu : (L'' : Set M) = (L : Set M) ∪ (L' : Set M)) :
    μ (SkeinModule.mk o R A L) (SkeinModule.mk o R A L') = SkeinModule.mk o R A L'' :=
  ((isUnionProduct_iff μ).1 h).2.2.2 L L' L'' hd hu

/-- The class of the empty link is a unit of the product under disjoint union, on both sides. -/
theorem isUnionProduct_mk_empty [T2Space M]
    {μ : SkeinModule o R A →ₗ[R] SkeinModule o R A →ₗ[R] SkeinModule o R A}
    (h : SkeinModule.IsUnionProduct μ) (x : SkeinModule o R A) :
    μ (SkeinModule.mk o R A ∅) x = x ∧ μ x (SkeinModule.mk o R A ∅) = x := by
  obtain ⟨hcomm, -, hone, -⟩ := (isUnionProduct_iff μ).1 h
  exact ⟨hone x, (hcomm x _).trans (hone x)⟩

/-- The product under disjoint union is commutative and associative. -/
theorem isUnionProduct_comm_assoc [T2Space M]
    {μ : SkeinModule o R A →ₗ[R] SkeinModule o R A →ₗ[R] SkeinModule o R A}
    (h : SkeinModule.IsUnionProduct μ) (x y z : SkeinModule o R A) :
    μ x y = μ y x ∧ μ (μ x y) z = μ x (μ y z) := by
  obtain ⟨hcomm, hassoc, -, -⟩ := (isUnionProduct_iff μ).1 h
  exact ⟨hcomm x y, hassoc x y z⟩

/-- **The link with algebras under disjoint union.**  Whenever a linear isomorphism `e` onto a
commutative algebra `V`, in any universe, makes the skein module an algebra under disjoint union,
the product of `V` carried back along `e` is a product under disjoint union. -/
theorem exists_isUnionProduct_of_isUnionAlgebra [T2Space M] {V : Type*} [CommRing V] [Algebra R V]
    {e : SkeinModule o R A ≃ₗ[R] V} (he : SkeinModule.IsUnionAlgebra e) :
    ∃ μ : SkeinModule o R A →ₗ[R] SkeinModule o R A →ₗ[R] SkeinModule o R A,
      SkeinModule.IsUnionProduct μ ∧ ∀ x y, e (μ x y) = e x * e y := by
  obtain ⟨μ, hμ, hcomm, hassoc, hone, hunion⟩ := exists_mul_of_isUnionAlgebra he
  exact ⟨μ, (isUnionProduct_iff μ).2 ⟨hcomm, hassoc, hone, hunion⟩, hμ⟩

/-- A product under disjoint union makes the skein module itself an algebra under disjoint union:
there are a commutative algebra and an isomorphism onto it, respecting disjoint union, which
carries the product to the product of the algebra. -/
theorem exists_isUnionAlgebra_of_isUnionProduct [T2Space M]
    {μ : SkeinModule o R A →ₗ[R] SkeinModule o R A →ₗ[R] SkeinModule o R A}
    (h : SkeinModule.IsUnionProduct μ) :
    ∃ (W : Type (max uM uR)) (_ : CommRing W) (_ : Algebra R W) (e : SkeinModule o R A ≃ₗ[R] W),
      SkeinModule.IsUnionAlgebra e ∧ ∀ x y, e (μ x y) = e x * e y :=
  h

/-! ### Failing cases -/

/-- A failing case: in a Hausdorff manifold, for `A ^ 3 = -1` as for `A = -1` and over a ring
which is not zero, the zero map is not the product under disjoint union, since the class of the
empty link is not zero. -/
theorem not_isUnionProduct_zero [T2Space M] [Nontrivial R] (hA : (A : R) ^ 3 = -1) :
    ¬ SkeinModule.IsUnionProduct
      (0 : SkeinModule o R A →ₗ[R] SkeinModule o R A →ₗ[R] SkeinModule o R A) := by
  intro h
  have h1 := (isUnionProduct_mk_empty h (SkeinModule.mk o R A ∅)).1
  have h2 := congrArg (SkeinModule.augmentation o R A hA) h1
  rw [SkeinModule.augmentation_mk_empty] at h2
  simp at h2

/-- A failing case: in a Hausdorff manifold, for `A ^ 3 = -1` and over a ring in which `2` is
not zero, the opposite of a product under disjoint union is not a product under disjoint union:
the square of the empty link would be minus the empty link. -/
theorem not_isUnionProduct_neg [T2Space M] (hA : (A : R) ^ 3 = -1) (h2 : (2 : R) ≠ 0)
    {μ : SkeinModule o R A →ₗ[R] SkeinModule o R A →ₗ[R] SkeinModule o R A}
    (h : SkeinModule.IsUnionProduct μ) : ¬ SkeinModule.IsUnionProduct (-μ) := by
  intro h'
  have h1 := (isUnionProduct_mk_empty h (SkeinModule.mk o R A ∅)).1
  have h1' := (isUnionProduct_mk_empty h' (SkeinModule.mk o R A ∅)).1
  rw [LinearMap.neg_apply, LinearMap.neg_apply, h1] at h1'
  have h3 := congrArg (SkeinModule.augmentation o R A hA) h1'
  rw [map_neg, SkeinModule.augmentation_mk_empty] at h3
  exact h2 (by linear_combination -h3)

end General

/-! ### The real line and the plane -/

section Real

variable (o : Manifold.Orientation 𝓘(ℝ, ℝ) ℝ) {R : Type uR} [CommRing R] {A : Rˣ}

/-- On the real line, whose only framed link is the empty one, a bilinear map on the skein
module is the product under disjoint union if and only if the square of the class of the empty
link is the class of the empty link. -/
theorem isUnionProduct_real_iff
    (μ : SkeinModule o R A →ₗ[R] SkeinModule o R A →ₗ[R] SkeinModule o R A) :
    SkeinModule.IsUnionProduct μ ↔
      μ (SkeinModule.mk o R A ∅) (SkeinModule.mk o R A ∅) = SkeinModule.mk o R A ∅ := by
  constructor
  · intro h
    exact (isUnionProduct_mk_empty h _).1
  · intro h
    have key : ∀ x y, μ x y =
        (SkeinModule.realCoeff o R A x * SkeinModule.realCoeff o R A y) •
          SkeinModule.mk o R A ∅ := by
      intro x y
      have hx := SkeinModule.eq_realCoeff_smul o R A x
      have hy := SkeinModule.eq_realCoeff_smul o R A y
      calc μ x y = μ (SkeinModule.realCoeff o R A x • SkeinModule.mk o R A ∅)
            (SkeinModule.realCoeff o R A y • SkeinModule.mk o R A ∅) := by rw [← hx, ← hy]
        _ = _ := by rw [LinearMap.map_smul₂, map_smul, h, smul_smul]
    have hc : ∀ x y, SkeinModule.realCoeff o R A (μ x y) =
        SkeinModule.realCoeff o R A x * SkeinModule.realCoeff o R A y := by
      intro x y
      rw [key x y, map_smul, SkeinModule.realCoeff_mk, smul_eq_mul, mul_one]
    refine (isUnionProduct_iff μ).2 ⟨fun x y => ?_, fun x y z => ?_, fun x => ?_,
      fun L L' L'' _ _ => ?_⟩
    · rw [key x y, key y x, mul_comm]
    · rw [key (μ x y) z, key x (μ y z), hc, hc, mul_assoc]
    · rw [key, SkeinModule.realCoeff_mk, one_mul]
      exact (SkeinModule.eq_realCoeff_smul o R A x).symm
    · rw [FramedLink.eq_empty_of_real L, FramedLink.eq_empty_of_real L',
        FramedLink.eq_empty_of_real L'', h]

end Real

section Plane

/-- **The plane has no product under disjoint union.**  Over a ring which is not zero and for
every `A`, no bilinear map on the skein module of the plane `ℂ` is a product under disjoint
union: there two nested annuli and two annuli side by side are different unions of the same two
classes. -/
theorem not_isUnionProduct_plane (o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ) {R : Type uR}
    [CommRing R] [Nontrivial R] {A : Rˣ}
    (μ : SkeinModule o R A →ₗ[R] SkeinModule o R A →ₗ[R] SkeinModule o R A) :
    ¬ SkeinModule.IsUnionProduct μ := by
  rintro ⟨V, _, _, e, he, -⟩
  exact not_isUnionAlgebra_plane o A e he

end Plane

/-! ### The skein algebra of `ℝ³` -/

section Euclidean

/-- **The skein algebra of `ℝ³`.**  For `A ^ 3 = -1`, as for `A = -1`, the skein module of `ℝ³`
has exactly one product under disjoint union.  The product of the classes of two framed links
with `k` and `k'` core curves, knotted and linked in any way and disjoint or not, is
`(A + A⁻¹) ^ (k + k')` times the class of the empty link; at `A = -1` this is
`(-2) ^ (k + k')`. -/
theorem exists_isUnionProduct_euclidean {R : Type uR} [CommRing R] {A : Rˣ}
    (hA : (A : R) ^ 3 = -1) :
    ∃ μ : SkeinModule (Manifold.Orientation.euclidean 3) R A →ₗ[R]
        SkeinModule (Manifold.Orientation.euclidean 3) R A →ₗ[R]
        SkeinModule (Manifold.Orientation.euclidean 3) R A,
      SkeinModule.IsUnionProduct μ ∧
      (∀ μ' : SkeinModule (Manifold.Orientation.euclidean 3) R A →ₗ[R]
          SkeinModule (Manifold.Orientation.euclidean 3) R A →ₗ[R]
          SkeinModule (Manifold.Orientation.euclidean 3) R A,
        SkeinModule.IsUnionProduct μ' → μ' = μ) ∧
      ∀ (k k' : ℕ) (L L' : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
        (c : Fin k → C(Circle, EuclideanSpace ℝ (Fin 3)))
        (c' : Fin k' → C(Circle, EuclideanSpace ℝ (Fin 3))), L.HasCores c → L'.HasCores c' →
        μ (SkeinModule.mk (Manifold.Orientation.euclidean 3) R A L)
            (SkeinModule.mk (Manifold.Orientation.euclidean 3) R A L') =
          ((A : R) + ((A⁻¹ : Rˣ) : R)) ^ (k + k') •
            SkeinModule.mk (Manifold.Orientation.euclidean 3) R A ∅ := by
  obtain ⟨e, he, -, hval⟩ := exists_isUnionAlgebra_euclidean hA
  obtain ⟨μ, hμ, hmul⟩ := exists_isUnionProduct_of_isUnionAlgebra he
  have he1 : e (SkeinModule.mk (Manifold.Orientation.euclidean 3) R A ∅) = 1 := he.1
  have hspan := SkeinModule.span_mk_empty (R := R) A
  refine ⟨μ, hμ, fun μ' hμ' => ?_, fun k k' L L' c c' hc hc' => e.injective ?_⟩
  · have h1 := (isUnionProduct_mk_empty hμ
      (SkeinModule.mk (Manifold.Orientation.euclidean 3) R A ∅)).1
    have h1' := (isUnionProduct_mk_empty hμ'
      (SkeinModule.mk (Manifold.Orientation.euclidean 3) R A ∅)).1
    refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
    have hx : x ∈ Submodule.span R {SkeinModule.mk (Manifold.Orientation.euclidean 3) R A ∅} :=
      hspan ▸ Submodule.mem_top
    have hy : y ∈ Submodule.span R {SkeinModule.mk (Manifold.Orientation.euclidean 3) R A ∅} :=
      hspan ▸ Submodule.mem_top
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hx
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hy
    rw [LinearMap.map_smul₂, map_smul, LinearMap.map_smul₂, map_smul, h1, h1']
  · rw [hmul, hval k L c hc, hval k' L' c' hc', map_smul, he1, smul_eq_mul, mul_one, pow_add]

/-- **The source's algebra: `ℝ³`, the complex numbers, `A = -1`.**  There is a trivial framed
knot `O` in `ℝ³` such that, for every product under disjoint union on the skein module of `ℝ³`
over the complex numbers at `A = -1`, the class of `O` is `-2` times the class of the empty link
and the product of `O` with itself is four times the class of the empty link.  This is not the
class of `O`, although `O` is the union of `O` with itself: two links are multiplied by taking
the union of disjoint copies of them. -/
theorem exists_knot_mul_self :
    ∃ O : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
      IsTrivialUnion (Manifold.Orientation.euclidean 3) ∅ O ∧
      ∀ μ : SkeinModule (Manifold.Orientation.euclidean 3) ℂ (-1) →ₗ[ℂ]
          SkeinModule (Manifold.Orientation.euclidean 3) ℂ (-1) →ₗ[ℂ]
          SkeinModule (Manifold.Orientation.euclidean 3) ℂ (-1),
        SkeinModule.IsUnionProduct μ →
        SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ (-1) O =
          (-2 : ℂ) • SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ (-1) ∅ ∧
        μ (SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ (-1) O)
            (SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ (-1) O) =
          (4 : ℂ) • SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ (-1) ∅ ∧
        μ (SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ (-1) O)
            (SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ (-1) O) ≠
          SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ (-1) O := by
  refine ⟨Kink.roundRing, Kink.isTrivialUnion_roundRing, fun μ hμ => ?_⟩
  have hA : (((-1 : ℂˣ) : ℂˣ) : ℂ) ^ 3 = -1 := by norm_num
  have hO : SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ (-1) Kink.roundRing =
      (-2 : ℂ) • SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ (-1) ∅ := by
    rw [SkeinModule.mk_trivialUnion _ ℂ (-1) Kink.isTrivialUnion_roundRing, ← neg_smul]
    congr 1
    norm_num
  have h1 := (isUnionProduct_mk_empty hμ
    (SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ (-1) ∅)).1
  have h4 : μ (SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ (-1) Kink.roundRing)
      (SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ (-1) Kink.roundRing) =
      (4 : ℂ) • SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ (-1) ∅ := by
    rw [hO, LinearMap.map_smul₂, map_smul, h1, smul_smul]
    norm_num
  refine ⟨hO, h4, fun h => ?_⟩
  rw [h4, hO] at h
  have h2 := congrArg (SkeinModule.augmentation (Manifold.Orientation.euclidean 3) ℂ (-1) hA) h
  rw [map_smul, map_smul, SkeinModule.augmentation_mk_empty] at h2
  norm_num at h2

end Euclidean

/-! ### Thickened surfaces -/

section Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type uM} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {o : Manifold.Orientation I F} {R : Type uR} [CommRing R] {A : Rˣ}

/-- **On a thickened surface the product under disjoint union is the stacking product.**  A
product under disjoint union on the skein module of `F × ℝ` is the product
`Skein.SkeinAlgebra.mul` of the skein algebra of the surface `F`, in which the first link is
placed above the second: two links stacked one above the other are disjoint.  So a thickened
surface has at most one product under disjoint union. -/
theorem eq_mul_of_isUnionProduct [T2Space F]
    {μ : SkeinModule (thickenedOrientation o) R A →ₗ[R]
      SkeinModule (thickenedOrientation o) R A →ₗ[R] SkeinModule (thickenedOrientation o) R A}
    (h : SkeinModule.IsUnionProduct μ) : μ = SkeinAlgebra.mul o R A := by
  obtain ⟨V, _, _, e, he, hμ⟩ := h
  refine LinearMap.ext fun x => LinearMap.ext fun y => e.injective ?_
  rw [hμ, map_mul_of_isUnionAlgebra he]

/-- On a thickened surface, the product of the classes of two framed links under disjoint union
is the class of the first link stacked above the second. -/
theorem isUnionProduct_mk_mk_eq_mk_stack [T2Space F]
    {μ : SkeinModule (thickenedOrientation o) R A →ₗ[R]
      SkeinModule (thickenedOrientation o) R A →ₗ[R] SkeinModule (thickenedOrientation o) R A}
    (h : SkeinModule.IsUnionProduct μ) (L₁ L₂ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) :
    μ (SkeinModule.mk (thickenedOrientation o) R A L₁)
        (SkeinModule.mk (thickenedOrientation o) R A L₂) =
      SkeinModule.mk (thickenedOrientation o) R A (L₁.stack L₂) := by
  rw [eq_mul_of_isUnionProduct h, SkeinAlgebra.mul_apply, SkeinAlgebra.mk_mul_mk]

/-- A failing case: when the stacking products of two skeins of a thickened surface in the two
orders differ, as they do for two curves of the torus meeting once at a generic `A`, the skein
module of the thickened surface has no product under disjoint union. -/
theorem not_isUnionProduct_of_mul_ne [T2Space F] {x y : SkeinModule (thickenedOrientation o) R A}
    (hxy : SkeinAlgebra.mul o R A x y ≠ SkeinAlgebra.mul o R A y x)
    (μ : SkeinModule (thickenedOrientation o) R A →ₗ[R]
      SkeinModule (thickenedOrientation o) R A →ₗ[R] SkeinModule (thickenedOrientation o) R A) :
    ¬ SkeinModule.IsUnionProduct μ := by
  intro h
  have h1 := (isUnionProduct_comm_assoc h x y x).1
  rw [eq_mul_of_isUnionProduct h] at h1
  exact hxy h1

end Surface

end Skein.UnionProductSanity
