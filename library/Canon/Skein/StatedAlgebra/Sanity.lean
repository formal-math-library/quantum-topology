/-
Tests of the product of the stated skein algebra.
-/
import Canon.Skein.StatedAlgebra
import Canon.Lemmas.Skein.StatedAlgebra
import Canon.Lemmas.Skein.StatedFree
import Canon.Skein.Stated.Sanity
import Canon.Skein.Bigon
import Canon.Lemmas.Skein.BigonBasis
import Canon.Lemmas.Skein.BigonHeightExchange
import Canon.Lemmas.Skein.BigonLevelClass
import Canon.Lemmas.Skein.BigonTriangleExchange
import Canon.Lemmas.Skein.BigonIso
import Canon.Lemmas.Skein.StatedDisjointSum
import Canon.Lemmas.Skein.StatedEmbedding
import Canon.Lemmas.Skein.MonogonSpan
import Canon.Lemmas.Skein.ReflectedArc
import Canon.Lemmas.Skein.StatedReflection.Map
import Canon.Lemmas.Skein.StackCommute
import Canon.Lemmas.Skein.CommutativeAtSign
import Canon.Lemmas.Skein.Bridge.RibbonRel
import Canon.Surface.PuncturedBordered.Sanity

/-!
# Tests of the product of the stated skein algebra

* The product of the classes of two stated tangles is the class of their stack, in which the
  first tangle lies at positive and the second at negative heights; the class of the empty tangle
  is a unit; the product is associative and bilinear, and it is the product of the ring structure.
* The quotient map from the skein algebra of stated tangles is multiplicative; for a surface
  without boundary it is an isomorphism of algebras.
* The stated skein algebra as an object of the category of algebras: its elements are those of
  the stated skein module, its product is the stacking product and its unit is the class of the
  empty tangle.
* Which factor lies above: on the stated skein module of the manifold
  `EuclideanHalfSpace 2 × ℝ`, of dimension three, where there are no relations, there is a linear
  form that reads whether an end in the state `+` lies above all ends in the state `-`; it takes
  the value `1` on the product of an arc with ends `+` and an arc with ends `-`, and `0` on the
  product in the other order.  There the product is not commutative, and over the rational numbers, for
  `r = 2`, the product of two arcs is their stack with no scalar, a class that is not zero.
* A surface: in the stated skein algebra of the half-plane the trivial arc whose higher end has
  the state `+` and whose lower end has the state `-` is the scalar `r⁻¹`, the trivial arcs with
  two equal states are zero, and over the field with nine elements `𝔽₃[i]`, for `r = i`, the
  algebra is not the zero ring.
* A surface with two boundary edges: in the stated skein algebra of the bigon, the strip
  `[0, 1] × ℝ`, the product of two arcs across the strip is the class of two parallel arcs, the
  first factor above the second on both edges; when the two arcs have the same state on the left
  edge, it is `q⁻¹` times the class of the two arcs whose left ends have been exchanged in
  height.
* A surface with three boundary edges: in the stated skein algebra of the half-plane without
  two boundary points, a disc without three points of its boundary, with two explicit arcs around
  the two points, when `3 = 0` and `r² = -1` in the ring of coefficients, so that `q = -1`,
  the product of the arc around the first point and the arc around the second is the class of
  the diagram with the first arc above the second and is not the class of the diagram with the
  second arc above the first; the two arcs do not commute, and the algebra is not commutative.
* Another surface with three boundary edges: the strip `[0, 1] × ℝ` without the point `(1, 1/2)`
  of its right edge.  The arc across the strip at the level `1` and the arc at the level `0`
  leave the same boundary edge, the left edge, and end on two different boundary edges.  Their
  product is also the class of a diagram in which the first factor is above the second over the
  left edge and below it over the right edges: only the order of the ends over the common edge
  enters.  When the two arcs have the same state on the left edge, the product of their classes
  in the stated skein algebra is `q⁻¹ = r⁻²` times their product in the other order: the two
  classes commute when `r² = 1`, as do all elements of the subalgebra that they generate, and
  their two products are opposite when `r² = -1`.
* The classes of stated tangles span the stated skein algebra, and its product is the only
  bilinear product that sends two classes to the class of the stack; over a nonzero ring the
  stated skein algebra of `EuclideanHalfSpace 2 × ℝ` is not the zero algebra.
* The monogon: the half-plane is a punctured bordered surface, and in its stated skein algebra
  the four trivial arcs have the values `q^(-1/2)`, `-q^(-5/2)`, `0` and `0`; the whole algebra is
  the ring of coefficients.
* The reflected arcs of the monogon, whose higher end comes last along the boundary line: their
  values are `-q³` times those of the trivial arcs, `-q^(5/2)`, `q^(1/2)`, `0` and `0`.
* The bigon: its stated skein algebra is isomorphic to the quantum coordinate ring of `SL(2)` at
  the parameter `q²`, the four single arcs going to the four generators; the relations between
  the four arcs; the algebra is commutative when `q² = 1`.
* Generators and relations: the classes of stated tangles satisfy the defining relations, and a
  map on stated tangles that satisfies them factors through exactly one linear map on the stated
  skein algebra; the value `-q^(-5/2)` of the fourth trivial arc on every surface.
* Outside the surfaces of the sources: on a manifold whose dimension is not two the classes of
  stated tangles are linearly independent; on an annulus with a closed boundary component, the
  class of two radial arcs is killed by `q² - 1`.
* The stated skein algebra of a disjoint union of two surfaces is the tensor product of the two
  stated skein algebras.
* Reflection: on every Hausdorff surface the mirror image `(x, h) ↦ (x, -h)` of stated tangles
  gives an anti-isomorphism of the stated skein algebra at `r` onto the one at `r⁻¹`.
* Commutativity at `q = 1`: for every Hausdorff surface without boundary the stated skein
  algebra over the complex numbers is commutative when `r² = 1`.
* Locality: on every surface the classes of two stated tangles with disjoint projections, whose
  ends lie over different boundary components, commute, whatever the parameter.
-/

namespace Skein.StatedAlgebraSanity

open Set
open scoped Manifold ContDiff TensorProduct

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (R : Type*) [CommRing R] (r : Rˣ)

/-- The product of the classes of two stated tangles is the class of the first stacked above the
second. -/
theorem mul_mk_mk (T₁ T₂ : StatedTangle I (I.boundary S) ℤˣ) :
    StatedSkein.mul o R r (StatedSkein.mk o R r T₁) (StatedSkein.mk o R r T₂) =
      StatedSkein.mk o R r (T₁.stack T₂) :=
  StatedSkein.mk_mul_mk o R r T₁ T₂

/-- The product of the classes of two stated tangles is the class of a stated tangle in which the
first tangle has been moved to the positive heights by `t ↦ exp t` and the second to the negative
heights by `t ↦ -exp (-t)`, each end keeping its state. -/
theorem exists_mk_eq_mul_mk_mk (T₁ T₂ : StatedTangle I (I.boundary S) ℤˣ) :
    ∃ T : StatedTangle I (I.boundary S) ℤˣ,
      StatedSkein.mul o R r (StatedSkein.mk o R r T₁) (StatedSkein.mk o R r T₂) =
        StatedSkein.mk o R r T ∧
      T.1.1 = Prod.map id Real.exp '' T₁.1.1 ∪ Prod.map id (fun t => -Real.exp (-t)) '' T₂.1.1 ∧
      ∀ l, T.1.2 l =
        Prod.map id Real.exp '' T₁.1.2 l ∪ Prod.map id (fun t => -Real.exp (-t)) '' T₂.1.2 l :=
  ⟨T₁.stack T₂, mul_mk_mk o R r T₁ T₂, rfl, fun _ => rfl⟩

/-- The product of the ring structure of the stated skein algebra is the stacking product. -/
theorem mul_eq (x y : StatedSkein o R r) : StatedSkein.mul o R r x y = x * y :=
  rfl

/-- The class of the empty tangle is a right unit. -/
theorem mul_mk_empty (x : StatedSkein o R r) :
    StatedSkein.mul o R r x (StatedSkein.mk o R r (StatedTangle.empty I (I.boundary S) ℤˣ)) = x :=
  mul_one x

/-- The class of the empty tangle is a left unit. -/
theorem mk_empty_mul (x : StatedSkein o R r) :
    StatedSkein.mul o R r (StatedSkein.mk o R r (StatedTangle.empty I (I.boundary S) ℤˣ)) x = x :=
  one_mul x

/-- The stacking product is associative. -/
theorem mul_mul (x y z : StatedSkein o R r) :
    StatedSkein.mul o R r (StatedSkein.mul o R r x y) z =
      StatedSkein.mul o R r x (StatedSkein.mul o R r y z) :=
  mul_assoc x y z

/-- The stacking product is linear in each factor over the ring of coefficients. -/
theorem smul_mul_smul (a b : R) (x y : StatedSkein o R r) :
    StatedSkein.mul o R r (a • x) (b • y) = (a * b) • StatedSkein.mul o R r x y := by
  rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul, mul_comm]

/-- A scalar of the stated skein algebra is a multiple of the class of the empty tangle. -/
theorem algebraMap_eq (c : R) :
    algebraMap R (StatedSkein o R r) c =
      c • StatedSkein.mk o R r (StatedTangle.empty I (I.boundary S) ℤˣ) :=
  StatedSkein.algebraMap_apply o R r c

/-- The quotient map from the skein algebra of stated tangles, without boundary relations, is
multiplicative for the two stacking products. -/
theorem ofTangleSkein_mul (x y : TangleSkein o (I.boundary S) ℤˣ R (r ^ 2)) :
    StatedSkein.ofTangleSkein o R r (TangleSkein.mul o (I.boundary S) ℤˣ R (r ^ 2) x y) =
      StatedSkein.mul o R r (StatedSkein.ofTangleSkein o R r x)
        (StatedSkein.ofTangleSkein o R r y) :=
  StatedSkein.ofTangleSkein_mul o R r x y

/-- **A surface without boundary.**  If the boundary of `S` is empty, there are no boundary
relations, and the stated skein algebra is the skein algebra of `S`: the quotient map from the
skein algebra of tangles is an isomorphism of algebras that sends the class of a tangle to its
class. -/
theorem statedSkeinAlgebra_equiv_of_boundary_eq_empty (h : I.boundary S = ∅) :
    ∃ e : CoarseStatedSkein o R (r ^ 2) ≃ₐ[R] statedSkeinAlgebra o R r,
      ∀ T : StatedSurfaceTangle I S,
        e (CoarseStatedSkein.mk o R (r ^ 2) T) = StatedSkein.mk o R r T := by
  let f : CoarseStatedSkein o R (r ^ 2) →ₐ[R] statedSkeinAlgebra o R r :=
    AlgHom.ofLinearMap (StatedSkein.ofTangleSkein o R r)
      (StatedSanity.ofTangleSkein_mk o R r (StatedTangle.empty I (I.boundary S) ℤˣ))
      (StatedSkein.ofTangleSkein_mul o R r)
  have hf : Function.Bijective f :=
    ⟨StatedSanity.ofTangleSkein_injective_of_boundary_eq_empty o R r h,
      StatedSanity.ofTangleSkein_surjective o R r⟩
  exact ⟨AlgEquiv.ofBijective f hf, fun T => StatedSanity.ofTangleSkein_mk o R r T⟩

/-! ### The stated skein algebra as an object of the category of algebras -/

/-- The elements of the stated skein algebra are those of the stated skein module. -/
theorem statedSkeinAlgebra_carrier : (statedSkeinAlgebra o R r : Type _) = StatedSkein o R r :=
  rfl

/-- In the stated skein algebra the product of the classes of two stated tangles is the class of
the first stacked above the second. -/
theorem statedSkeinAlgebra_mk_mul_mk (T₁ T₂ : StatedSurfaceTangle I S) :
    (StatedSkein.mk o R r T₁ : statedSkeinAlgebra o R r) * StatedSkein.mk o R r T₂ =
      StatedSkein.mk o R r (T₁.stack T₂) :=
  mul_mk_mk o R r T₁ T₂

/-- The unit of the stated skein algebra is the class of the empty tangle: it is a unit on both
sides. -/
theorem statedSkeinAlgebra_one (x : statedSkeinAlgebra o R r) :
    (1 : statedSkeinAlgebra o R r) =
        StatedSkein.mk o R r (StatedTangle.empty I (I.boundary S) ℤˣ) ∧
      StatedSkein.mk o R r (StatedTangle.empty I (I.boundary S) ℤˣ) * x = x ∧
      x * StatedSkein.mk o R r (StatedTangle.empty I (I.boundary S) ℤˣ) = x :=
  ⟨rfl, one_mul x, mul_one x⟩

/-- The product of the stated skein algebra is the stacking product of the stated skein
module. -/
theorem statedSkeinAlgebra_mul (x y : statedSkeinAlgebra o R r) :
    x * y = StatedSkein.mul o R r x y :=
  rfl

/-- The scalars of the stated skein algebra are the multiples of the class of the empty
tangle, for the scalar multiplication of the stated skein module. -/
theorem statedSkeinAlgebra_algebraMap (c : R) :
    algebraMap R (statedSkeinAlgebra o R r) c =
      c • StatedSkein.mk o R r (StatedTangle.empty I (I.boundary S) ℤˣ) :=
  algebraMap_eq o R r c

/-- The quotient map from the skein module of stated tangles, without boundary relations, sends
a product of two classes of stated tangles, taken there by stacking, to the product of their
classes in the stated skein algebra. -/
theorem ofTangleSkein_mk_stack (T₁ T₂ : StatedSurfaceTangle I S) :
    StatedSkein.ofTangleSkein o R r (CoarseStatedSkein.mk o R (r ^ 2) (T₁.stack T₂)) =
      (StatedSkein.mk o R r T₁ : statedSkeinAlgebra o R r) * StatedSkein.mk o R r T₂ :=
  (mul_mk_mk o R r T₁ T₂).symm

end General

/-! ### A manifold of dimension three -/

section ThickHalfPlane

variable (R : Type*) [CommRing R] (r : Rˣ)

open Classical in
/-- On the stated skein module of the manifold `EuclideanHalfSpace 2 × ℝ`, of dimension three and
with connected boundary, there is a linear form that reads whether an end in the state `+` lies above all ends in the
state `-`: the relations of the
stated skein module need charts of dimension two, so there are none, and the order of heights of
the ends is invariant under isotopy. -/
theorem exists_linear_thickHalfPlane :
    ∃ F : StatedSkein (thickenedOrientation halfPlaneOrientation) R r →ₗ[R] R,
      ∀ T : StatedTangle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
          (((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (EuclideanHalfSpace 2 × ℝ)) ℤˣ,
        F (StatedSkein.mk (thickenedOrientation halfPlaneOrientation) R r T) =
          if ∃ p ∈ T.1.2 1, ∀ p' ∈ T.1.2 (-1), p'.2 < p.2 then 1 else 0 :=
  ⟨StatedSkein.endAboveFunctional _ finrank_thickHalfPlane_ne
      isPreconnected_boundary_thickHalfPlane R r,
    StatedSkein.endAboveFunctional_mk _ finrank_thickHalfPlane_ne
      isPreconnected_boundary_thickHalfPlane R r⟩

open Classical in
/-- **The first factor lies above the second.**  On the stated skein module of the manifold
`EuclideanHalfSpace 2 × ℝ` there is a linear form with the value `1` on the classes of the tangles
having an end in the state `+` above all ends in the state `-`, and `0` on those of the others;
it takes the value `1` on the product of the arc with ends `+` and the arc with ends `-`, and `0`
on the product in the other order. -/
theorem exists_linear_mul_mk_thickArc :
    ∃ F : StatedSkein (thickenedOrientation halfPlaneOrientation) R r →ₗ[R] R,
      (∀ T : StatedTangle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
          (((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (EuclideanHalfSpace 2 × ℝ)) ℤˣ,
        F (StatedSkein.mk (thickenedOrientation halfPlaneOrientation) R r T) =
          if ∃ p ∈ T.1.2 1, ∀ p' ∈ T.1.2 (-1), p'.2 < p.2 then 1 else 0) ∧
      F (StatedSkein.mul (thickenedOrientation halfPlaneOrientation) R r
          (StatedSkein.mk _ R r (thickArc 1)) (StatedSkein.mk _ R r (thickArc (-1)))) = 1 ∧
      F (StatedSkein.mul (thickenedOrientation halfPlaneOrientation) R r
          (StatedSkein.mk _ R r (thickArc (-1))) (StatedSkein.mk _ R r (thickArc 1))) = 0 := by
  obtain ⟨F, hF⟩ := exists_linear_thickHalfPlane R r
  refine ⟨F, hF, ?_, ?_⟩
  · rw [mul_mk_mk, hF]
    exact if_pos (StatedTangle.hasEndAbove_stack (thickArc_ends_nonempty 1)
      (thickArc_ends_eq_empty (by decide)))
  · rw [mul_mk_mk, hF]
    exact if_neg (StatedTangle.not_hasEndAbove_stack (thickArc_ends_eq_empty (by decide))
      (thickArc_ends_nonempty (-1)))

open Classical in
/-- **In the algebra the first factor lies above the second.**  The linear form that reads
whether an end in the state `+` lies above all ends in the state `-` takes the value `1` on the
product, in the stated skein algebra of `EuclideanHalfSpace 2 × ℝ`, of the arc with ends `+` and
the arc with ends `-`, and `0` on their product in the other order. -/
theorem exists_linear_mk_mul_mk_thickArc :
    ∃ F : statedSkeinAlgebra (thickenedOrientation halfPlaneOrientation) R r →ₗ[R] R,
      (∀ T : StatedTangle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
          (((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (EuclideanHalfSpace 2 × ℝ)) ℤˣ,
        F (StatedSkein.mk (thickenedOrientation halfPlaneOrientation) R r T) =
          if ∃ p ∈ T.1.2 1, ∀ p' ∈ T.1.2 (-1), p'.2 < p.2 then 1 else 0) ∧
      F (StatedSkein.mk _ R r (thickArc 1) * StatedSkein.mk _ R r (thickArc (-1))) = 1 ∧
      F (StatedSkein.mk _ R r (thickArc (-1)) * StatedSkein.mk _ R r (thickArc 1)) = 0 :=
  exists_linear_mul_mk_thickArc R r

/-- **The stacking product is not commutative** on the stated skein module of the manifold
`EuclideanHalfSpace 2 × ℝ`: for the arc over the path `t ↦ ((t (1 - t), t), 0)` with heights from
`0` to `3`, once with both ends in the state `+` and once with both ends in the state `-`, the
two products differ. -/
theorem exists_mul_ne_mul [Nontrivial R] :
    ∃ T₁ T₂ : StatedTangle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
        (((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (EuclideanHalfSpace 2 × ℝ)) ℤˣ,
      T₁.1.1 = {p | ∃ t ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc (-1 : ℝ) 1,
        p.1.1.val 0 = t * (1 - t) ∧ p.1.1.val 1 = t ∧ p.1.2 = 0 ∧ p.2 = 3 * t + 1 / 2 * s} ∧
      T₂.1.1 = T₁.1.1 ∧ T₁.1.2 (-1) = ∅ ∧ T₂.1.2 1 = ∅ ∧
      StatedSkein.mul (thickenedOrientation halfPlaneOrientation) R r
          (StatedSkein.mk _ R r T₁) (StatedSkein.mk _ R r T₂) ≠
        StatedSkein.mul (thickenedOrientation halfPlaneOrientation) R r
          (StatedSkein.mk _ R r T₂) (StatedSkein.mk _ R r T₁) := by
  obtain ⟨F, -, h₁, h₂⟩ := exists_linear_mul_mk_thickArc R r
  refine ⟨thickArc 1, thickArc (-1), thickArc_bands 1, (thickArc_bands (-1)).trans
    (thickArc_bands 1).symm, thickArc_ends_eq_empty (by decide),
    thickArc_ends_eq_empty (by decide), fun h => ?_⟩
  rw [h, h₂] at h₁
  exact zero_ne_one h₁

/-- The stated skein algebra of the manifold `EuclideanHalfSpace 2 × ℝ` is not commutative. -/
theorem statedSkeinAlgebra_not_commutative [Nontrivial R] :
    ∃ x y : statedSkeinAlgebra (thickenedOrientation halfPlaneOrientation) R r, x * y ≠ y * x := by
  obtain ⟨T₁, T₂, -, -, -, -, h⟩ := exists_mul_ne_mul R r
  exact ⟨StatedSkein.mk _ R r T₁, StatedSkein.mk _ R r T₂, h⟩

/-- **No scalar in the product.**  Over the rational numbers, for `r = 2`, the product of the arc
with both ends in the state `+` and the arc with both ends in the state `-` is the class of their
stack, computed from the definition of the product, and that class is not zero: a product scaled
by `r ^ 2 = 4` fails this. -/
theorem mul_mk_thickArc_rat :
    StatedSkein.mul (thickenedOrientation halfPlaneOrientation) ℚ (Units.mk0 2 two_ne_zero)
        (StatedSkein.mk _ ℚ _ (thickArc 1)) (StatedSkein.mk _ ℚ _ (thickArc (-1))) =
      StatedSkein.mk _ ℚ _ ((thickArc 1).stack (thickArc (-1))) ∧
    StatedSkein.mk (thickenedOrientation halfPlaneOrientation) ℚ (Units.mk0 2 two_ne_zero)
        ((thickArc 1).stack (thickArc (-1))) ≠ 0 := by
  refine ⟨(RelatorAlgebra.mul_mk_single (statedSkeinSubmodule _ ℚ _)
    (StatedStack.mapDomain_mul_left_mem _ ℚ _) (StatedStack.mapDomain_mul_right_mem _ ℚ _)
    (Quot.mk _ (thickArc 1)) (Quot.mk _ (thickArc (-1))) 1 1).trans (by rw [mul_one]; rfl),
    fun h => ?_⟩
  have key := StatedSkein.endAboveFunctional_mk (thickenedOrientation halfPlaneOrientation)
    finrank_thickHalfPlane_ne isPreconnected_boundary_thickHalfPlane ℚ (Units.mk0 2 two_ne_zero)
    ((thickArc 1).stack (thickArc (-1)))
  rw [h, map_zero, if_pos (StatedTangle.hasEndAbove_stack
    (thickArc_ends_nonempty 1) (thickArc_ends_eq_empty (by decide)))] at key
  exact zero_ne_one key

end ThickHalfPlane

/-! ### A surface: the half-plane -/

section HalfPlane

variable (R : Type*) [CommRing R] (r : Rˣ)

/-- **The stated skein algebra of the half-plane.**  In this algebra the class of the trivial arc
whose higher end has the state `+` and whose lower end has the state `-` is the scalar `r⁻¹`,
that is `q^(-1/2)` times the unit; the trivial arc with the state `+` on both ends is zero, so
every product with it is zero; and over the field with nine elements `𝔽₃[i]`, for `r = i`, the
algebra is not the zero ring. -/
theorem statedSkeinAlgebra_halfPlane :
    (StatedSkein.mk halfPlaneOrientation R r (returnTangle 1 (-1)) :
        statedSkeinAlgebra halfPlaneOrientation R r) =
        algebraMap R (statedSkeinAlgebra halfPlaneOrientation R r) ((r⁻¹ : Rˣ) : R) ∧
      (∀ x y : statedSkeinAlgebra halfPlaneOrientation R r,
        x * StatedSkein.mk halfPlaneOrientation R r (returnTangle 1 1) * y = 0) ∧
      Nontrivial (statedSkeinAlgebra halfPlaneOrientation F9 F9.i) := by
  refine ⟨?_, fun x y => ?_, ⟨⟨1, 0, ?_⟩⟩⟩
  · rw [Algebra.algebraMap_eq_smul_one]
    exact StatedSanity.mk_returnTangle_pos_neg R r
  · rw [(StatedSanity.mk_returnTangle_same R r).1, mul_zero, zero_mul]
  · exact StatedSanity.mk_empty_ne_zero_halfPlane F9.three_eq_zero F9.i_sq

/-- **The four trivial arcs of the monogon.**  The half-plane with its orientation is a punctured
bordered surface, the closed disc without one point of its boundary.  The trivial arc
`returnTangle μ ν` ends over the boundary points `(0, -1)` and `(0, 1)`: its end with the state
`μ` has the heights `[3/4, 5/4]` and its end with the state `ν` the heights `[-1/4, 1/4]`, so
`μ` is the state of the higher end.  In the stated skein algebra its class is the scalar
`q^(-1/2) = r⁻¹` for the states `(+, -)`, the scalar `-q^(-5/2) = -r⁻⁵` for the states `(-, +)`,
and zero when the two states are equal. -/
theorem statedSkeinAlgebra_monogon_trivialArc_values :
    Surface.IsPuncturedBordered halfPlaneOrientation ∧
      (∀ (μ ν l : ℤˣ) (p : EuclideanHalfSpace 2 × ℝ), p ∈ (returnTangle μ ν).1.2 l ↔
        (p.1.1 0 = 0 ∧ p.1.1 1 = -1 ∧ |p.2 - 1| ≤ 1 / 4) ∧ μ = l ∨
          (p.1.1 0 = 0 ∧ p.1.1 1 = 1 ∧ |p.2| ≤ 1 / 4) ∧ ν = l) ∧
      (StatedSkein.mk halfPlaneOrientation R r (returnTangle 1 (-1)) :
          statedSkeinAlgebra halfPlaneOrientation R r) =
        algebraMap R (statedSkeinAlgebra halfPlaneOrientation R r) ((r⁻¹ : Rˣ) : R) ∧
      (StatedSkein.mk halfPlaneOrientation R r (returnTangle (-1) 1) :
          statedSkeinAlgebra halfPlaneOrientation R r) =
        algebraMap R (statedSkeinAlgebra halfPlaneOrientation R r) (-(((r ^ 5)⁻¹ : Rˣ) : R)) ∧
      (StatedSkein.mk halfPlaneOrientation R r (returnTangle 1 1) :
          statedSkeinAlgebra halfPlaneOrientation R r) = 0 ∧
      (StatedSkein.mk halfPlaneOrientation R r (returnTangle (-1) (-1)) :
          statedSkeinAlgebra halfPlaneOrientation R r) = 0 := by
  refine ⟨Surface.PuncturedBorderedSanity.isPuncturedBordered_halfPlane _,
    fun μ ν l p => mem_returnTangle_ends μ ν l p, ?_, ?_,
    (StatedSanity.mk_returnTangle_same R r).1, (StatedSanity.mk_returnTangle_same R r).2⟩
  · rw [Algebra.algebraMap_eq_smul_one]
    exact StatedSanity.mk_returnTangle_pos_neg R r
  · rw [Algebra.algebraMap_eq_smul_one, neg_smul]
    exact StatedSanity.mk_returnTangle_neg_pos R r

/-- **The stated skein algebra of the monogon is the ring of coefficients.**  The half-plane is the
closed disc without one point of its boundary.  Every element of its stated skein algebra is a
multiple of the class of the empty tangle by exactly one scalar: the structure map from `R` to the
algebra is bijective, for every commutative ring `R` and every unit `r`. -/
theorem statedSkeinAlgebra_monogon_bijective_algebraMap :
    Function.Bijective (algebraMap R (statedSkeinAlgebra halfPlaneOrientation R r)) := by
  refine ⟨fun c d h => ?_, fun x => ?_⟩
  · rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one] at h
    exact (StatedSkein.existsUnique_smul_one_eq_halfPlane R r _).unique h rfl
  · obtain ⟨c, hc, -⟩ := StatedSkein.existsUnique_smul_one_eq_halfPlane R r x
    exact ⟨c, (Algebra.algebraMap_eq_smul_one c).trans hc⟩

/-- **The four reflected arcs of the monogon.**  The arc `mirrorTangle μ ν` is the trivial arc
seen in a mirror: its end with the state `μ` lies over the boundary point `(0, 1)` at the heights
`[3/4, 5/4]` and its end with the state `ν` over `(0, -1)` at the heights `[-1/4, 1/4]`, so the
higher end now comes last along the boundary line.  No defining relation is about this arc.  Its
class in the stated skein algebra is `-q³ = -r⁶` times the value of the trivial arc with the
same two states: `-q^(5/2) = -r⁵` for the states `(+, -)`, `q^(1/2) = r` for the states
`(-, +)`, and zero when the two states are equal. -/
theorem statedSkeinAlgebra_monogon_mirrorArc_values :
    (∀ (μ ν l : ℤˣ) (p : EuclideanHalfSpace 2 × ℝ), p ∈ (mirrorTangle μ ν).1.2 l ↔
        (p.1.1 0 = 0 ∧ p.1.1 1 = 1 ∧ |p.2 - 1| ≤ 1 / 4) ∧ μ = l ∨
          (p.1.1 0 = 0 ∧ p.1.1 1 = -1 ∧ |p.2| ≤ 1 / 4) ∧ ν = l) ∧
      (StatedSkein.mk halfPlaneOrientation R r (mirrorTangle 1 (-1)) :
          statedSkeinAlgebra halfPlaneOrientation R r) =
        algebraMap R (statedSkeinAlgebra halfPlaneOrientation R r) (-((r ^ 5 : Rˣ) : R)) ∧
      (StatedSkein.mk halfPlaneOrientation R r (mirrorTangle (-1) 1) :
          statedSkeinAlgebra halfPlaneOrientation R r) =
        algebraMap R (statedSkeinAlgebra halfPlaneOrientation R r) (r : R) ∧
      (StatedSkein.mk halfPlaneOrientation R r (mirrorTangle 1 1) :
          statedSkeinAlgebra halfPlaneOrientation R r) = 0 ∧
      (StatedSkein.mk halfPlaneOrientation R r (mirrorTangle (-1) (-1)) :
          statedSkeinAlgebra halfPlaneOrientation R r) = 0 := by
  have e1 : IsQuantumTrace.returnValue (R := R) r⁻¹ 1 (-1) = -((r ^ 5 : Rˣ) : R) := by
    simp [IsQuantumTrace.returnValue]
  have e2 : IsQuantumTrace.returnValue (R := R) r⁻¹ (-1) 1 = (r : R) := by
    simp [IsQuantumTrace.returnValue]
  have e3 : ∀ μ : ℤˣ, IsQuantumTrace.returnValue (R := R) r⁻¹ μ μ = 0 := fun μ => by
    simp [IsQuantumTrace.returnValue]
  refine ⟨fun μ ν l p => mem_mirrorTangle_ends μ ν l p, ?_, ?_, ?_, ?_⟩
  · rw [Algebra.algebraMap_eq_smul_one, StatedSkein.mk_mirrorTangle, e1]
    rfl
  · rw [Algebra.algebraMap_eq_smul_one, StatedSkein.mk_mirrorTangle, e2]
    rfl
  · rw [StatedSkein.mk_mirrorTangle, e3, zero_smul]
  · rw [StatedSkein.mk_mirrorTangle, e3, zero_smul]

/-- **No scalar factor in the product.**  Over the field with nine elements, for `r = i`, the
product of the trivial arc with the states `(+, -)` with itself in the stated skein algebra of
the half-plane is the class of the two arcs stacked one above the other, and that class is not
zero: it is `r⁻² = -1` times the unit. -/
theorem mul_mk_returnTangle_self_F9 :
    StatedSkein.mul halfPlaneOrientation F9 F9.i
        (StatedSkein.mk halfPlaneOrientation F9 F9.i (returnTangle 1 (-1)))
        (StatedSkein.mk halfPlaneOrientation F9 F9.i (returnTangle 1 (-1))) =
      StatedSkein.mk halfPlaneOrientation F9 F9.i
        ((returnTangle 1 (-1)).stack (returnTangle 1 (-1))) ∧
    StatedSkein.mk halfPlaneOrientation F9 F9.i
        ((returnTangle 1 (-1)).stack (returnTangle 1 (-1))) ≠ 0 := by
  refine ⟨mul_mk_mk _ F9 F9.i _ _, fun h => ?_⟩
  rw [← mul_mk_mk _ F9 F9.i, StatedSanity.mk_returnTangle_pos_neg, LinearMap.map_smul₂,
    map_smul, smul_smul, ← Units.val_mul] at h
  exact StatedSanity.mk_empty_ne_zero_halfPlane F9.three_eq_zero F9.i_sq
    ((mul_mk_empty halfPlaneOrientation F9 F9.i _).symm.trans
      ((F9.i⁻¹ * F9.i⁻¹).isUnit.smul_eq_zero.1 h))

end HalfPlane

/-! ### A surface with two boundary edges: the bigon -/

section Bigon

variable (R : Type*) [CommRing R] (r : Rˣ)

/-- **The product of two arcs of the bigon.**  In the stated skein algebra of the bigon, the
strip `[0, 1] × ℝ`, the product of the class of the arc across the strip with the states `η₁`,
`μ₁` on the left and on the right edge and of the class of the arc with the states `η₀`, `μ₀` is
the class of two parallel arcs across the strip, of which the one with the states `η₁`, `μ₁`
ends above the other one on both edges: the first factor lies above the second. -/
theorem mul_arcs_bigon (η₀ η₁ μ₀ μ₁ : ℤˣ) :
    StatedSkein.mul Bigon.orientation R r
        (StatedSkein.mk Bigon.orientation R r (Bigon.arcs.tangle 1 ![η₁] ![μ₁]))
        (StatedSkein.mk Bigon.orientation R r (Bigon.arcs.tangle 1 ![η₀] ![μ₀])) =
      StatedSkein.mk Bigon.orientation R r (Bigon.arcs.tangle 1 ![η₀, η₁] ![μ₀, μ₁]) := by
  have h := Bigon.mk_arcs_one_succ R r ![η₀, η₁] ![μ₀, μ₁]
  have e1 : (fun j : Fin 1 => (![η₀, η₁] : Fin 2 → ℤˣ) j.castSucc) = ![η₀] := by
    funext j
    fin_cases j
    rfl
  have e2 : (fun j : Fin 1 => (![μ₀, μ₁] : Fin 2 → ℤˣ) j.castSucc) = ![μ₀] := by
    funext j
    fin_cases j
    rfl
  rw [e1, e2] at h
  exact h.symm

/-- **Height exchange in the bigon.**  The product of two arcs of the bigon with the same state
`s` on the left edge is `q⁻¹ = r⁻²` times the class of the two parallel arcs with the same
states whose left ends have been exchanged in height, the arc that ends higher on the right edge
ending lower on the left edge: moving an end above a neighbouring end with the same state on the
same boundary edge costs the factor `q⁻¹`, so the order of the factors matters on a surface. -/
theorem mul_arcs_bigon_eq_smul (s μ₀ μ₁ : ℤˣ) :
    StatedSkein.mul Bigon.orientation R r
        (StatedSkein.mk Bigon.orientation R r (Bigon.arcs.tangle 1 ![s] ![μ₁]))
        (StatedSkein.mk Bigon.orientation R r (Bigon.arcs.tangle 1 ![s] ![μ₀])) =
      (((r ^ 2)⁻¹ : Rˣ) : R) •
        StatedSkein.mk Bigon.orientation R r (Bigon.arcs.tangle (-1) ![s, s] ![μ₀, μ₁]) := by
  rw [mul_arcs_bigon]
  obtain ⟨Y, hY1, hY2, -, -⟩ := Bigon.exists_heightExchange R r
  have key := hY1 s s μ₀ μ₁
  rw [hY2, smul_zero, zero_add, Bigon.mk_levelTangle_eq_levelClass_univ,
    Bigon.mk_levelTangle_eq_levelClass_univ] at key
  rw [Bigon.mk_arcs_eq_levelClass, Bigon.mk_arcs_eq_levelClass]
  have e1 : Bigon.levelClass R r Finset.univ (fun j : Fin 2 => ((j : ℕ) : ℝ))
      (fun j => (((1 : ℤˣ) : ℤ) : ℝ) * ((j : ℕ) : ℝ)) (fun j => ((j : ℕ) : ℝ)) ![s, s]
        ![μ₀, μ₁] =
      Bigon.levelClass R r Finset.univ ![0, 1] ![0, 1] ![0, 1] ![s, s] ![μ₀, μ₁] := by
    refine Bigon.levelClass_congr R r ?_ ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
    · intro i _ j _
      fin_cases i <;> fin_cases j <;> simp
    · intro i _ j _
      fin_cases i <;> fin_cases j <;> simp
    · intro i _ j _
      fin_cases i <;> fin_cases j <;> simp
  have e2 : Bigon.levelClass R r Finset.univ (fun j : Fin 2 => ((j : ℕ) : ℝ))
      (fun j => (((-1 : ℤˣ) : ℤ) : ℝ) * ((j : ℕ) : ℝ)) (fun j => ((j : ℕ) : ℝ)) ![s, s]
        ![μ₀, μ₁] =
      Bigon.levelClass R r Finset.univ ![0, 1] ![1, 0] ![0, 1] ![s, s] ![μ₀, μ₁] := by
    refine Bigon.levelClass_congr R r ?_ ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
    · intro i _ j _
      fin_cases i <;> fin_cases j <;> simp
    · intro i _ j _
      fin_cases i <;> fin_cases j <;> simp
    · intro i _ j _
      fin_cases i <;> fin_cases j <;> simp
  rw [e1, e2]
  exact key

/-- **The stated skein algebra of the bigon is the quantum coordinate ring of `SL(2)`.**  There
is an isomorphism of algebras from the stated skein algebra of the bigon onto `O_{q²}(SL(2))`,
with `q² = r⁴`, under which the single arcs across the strip with the states `(+, +)`, `(+, -)`,
`(-, +)` and `(-, -)`, the state on the left edge first, go to the four generators `a`, `b`, `c`
and `d`. -/
theorem statedSkeinAlgebra_bigon_algEquiv_oqSL2 :
    ∃ φ : statedSkeinAlgebra Bigon.orientation R r ≃ₐ[R] QuantumGroup.OqSL2 R (r ^ 4),
      φ (Bigon.arcs R r ![1] ![1]) = QuantumGroup.OqSL2.a ∧
        φ (Bigon.arcs R r ![1] ![-1]) = QuantumGroup.OqSL2.b ∧
        φ (Bigon.arcs R r ![-1] ![1]) = QuantumGroup.OqSL2.c ∧
        φ (Bigon.arcs R r ![-1] ![-1]) = QuantumGroup.OqSL2.d :=
  Bigon.exists_algEquiv_oqSL2 R r

/-- **The relations between the four arcs of the bigon.**  Let `a`, `b`, `c`, `d` be the classes
in the stated skein algebra of the bigon of the single arcs with the states `(+, +)`, `(+, -)`,
`(-, +)`, `(-, -)`.  For the stacking product they satisfy the relations of the quantum
coordinate ring at the parameter `q² = r⁴`: `b a = q² a b`, `c a = q² a c`, `d b = q² b d`,
`d c = q² c d`, `b c = c b`, and the two forms `a d - q⁻² b c = 1` and `d a - q² c b = 1` of the
quantum determinant. -/
theorem statedSkeinAlgebra_bigon_relations
    {a b c d : statedSkeinAlgebra Bigon.orientation R r} (ha : a = Bigon.arcs R r ![1] ![1])
    (hb : b = Bigon.arcs R r ![1] ![-1]) (hc : c = Bigon.arcs R r ![-1] ![1])
    (hd : d = Bigon.arcs R r ![-1] ![-1]) :
    b * a = ((r ^ 4 : Rˣ) : R) • (a * b) ∧ c * a = ((r ^ 4 : Rˣ) : R) • (a * c) ∧
      d * b = ((r ^ 4 : Rˣ) : R) • (b * d) ∧ d * c = ((r ^ 4 : Rˣ) : R) • (c * d) ∧
      b * c = c * b ∧ a * d - (((r ^ 4)⁻¹ : Rˣ) : R) • (b * c) = 1 ∧
      d * a - ((r ^ 4 : Rˣ) : R) • (c * b) = 1 := by
  obtain ⟨φ, h1, h2, h3, h4⟩ := statedSkeinAlgebra_bigon_algEquiv_oqSL2 R r
  rw [← ha] at h1
  rw [← hb] at h2
  rw [← hc] at h3
  rw [← hd] at h4
  refine ⟨φ.injective ?_, φ.injective ?_, φ.injective ?_, φ.injective ?_, φ.injective ?_,
    φ.injective ?_, φ.injective ?_⟩
  · rw [map_mul, map_smul, map_mul, h1, h2, QuantumGroup.OqSL2.b_mul_a, Units.smul_def]
  · rw [map_mul, map_smul, map_mul, h1, h3, QuantumGroup.OqSL2.c_mul_a, Units.smul_def]
  · rw [map_mul, map_smul, map_mul, h2, h4, QuantumGroup.OqSL2.d_mul_b, Units.smul_def]
  · rw [map_mul, map_smul, map_mul, h3, h4, QuantumGroup.OqSL2.d_mul_c, Units.smul_def]
  · rw [map_mul, map_mul, h2, h3, QuantumGroup.OqSL2.b_mul_c]
  · rw [map_sub, map_mul, map_smul, map_mul, h1, h2, h3, h4, map_one, ← Units.smul_def,
      QuantumGroup.OqSL2.a_mul_d_sub]
  · rw [map_sub, map_mul, map_smul, map_mul, h1, h2, h3, h4, map_one, ← Units.smul_def,
      QuantumGroup.OqSL2.d_mul_a_sub]

/-- At the parameter `1` any two elements of the quantum coordinate ring of `SL(2)` commute. -/
theorem oqSL2_mul_comm {q : Rˣ} (hq : q = 1) (u v : QuantumGroup.OqSL2 R q) : u * v = v * u := by
  subst hq
  have hab : Commute (QuantumGroup.OqSL2.a : QuantumGroup.OqSL2 R 1) QuantumGroup.OqSL2.b := by
    have h := QuantumGroup.OqSL2.b_mul_a (R := R) (q := 1)
    rw [one_smul] at h
    exact h.symm
  have hac : Commute (QuantumGroup.OqSL2.a : QuantumGroup.OqSL2 R 1) QuantumGroup.OqSL2.c := by
    have h := QuantumGroup.OqSL2.c_mul_a (R := R) (q := 1)
    rw [one_smul] at h
    exact h.symm
  have hbd : Commute (QuantumGroup.OqSL2.b : QuantumGroup.OqSL2 R 1) QuantumGroup.OqSL2.d := by
    have h := QuantumGroup.OqSL2.d_mul_b (R := R) (q := 1)
    rw [one_smul] at h
    exact h.symm
  have hcd : Commute (QuantumGroup.OqSL2.c : QuantumGroup.OqSL2 R 1) QuantumGroup.OqSL2.d := by
    have h := QuantumGroup.OqSL2.d_mul_c (R := R) (q := 1)
    rw [one_smul] at h
    exact h.symm
  have hbc : Commute (QuantumGroup.OqSL2.b : QuantumGroup.OqSL2 R 1) QuantumGroup.OqSL2.c :=
    QuantumGroup.OqSL2.b_mul_c
  have had : Commute (QuantumGroup.OqSL2.a : QuantumGroup.OqSL2 R 1) QuantumGroup.OqSL2.d := by
    have h1 := QuantumGroup.OqSL2.a_mul_d_sub (R := R) (q := 1)
    have h2 := QuantumGroup.OqSL2.d_mul_a_sub (R := R) (q := 1)
    rw [inv_one, one_smul] at h1
    rw [one_smul] at h2
    have h3 : (QuantumGroup.OqSL2.a : QuantumGroup.OqSL2 R 1) * QuantumGroup.OqSL2.d =
        QuantumGroup.OqSL2.d * QuantumGroup.OqSL2.a := by
      rw [eq_add_of_sub_eq h1, eq_add_of_sub_eq h2, hbc.eq]
    exact h3
  have gen : ∀ g : QuantumGroup.OqSL2 R 1,
      (Commute g QuantumGroup.OqSL2.a ∧ Commute g QuantumGroup.OqSL2.b ∧
        Commute g QuantumGroup.OqSL2.c ∧ Commute g QuantumGroup.OqSL2.d) →
      ∀ w : QuantumGroup.OqSL2 R 1, Commute g w := by
    intro g hg w
    induction w using QuantumGroup.OqSL2.Presented.induction_on with
    | algebraMap c => exact Algebra.commute_algebraMap_right c g
    | a => exact hg.1
    | b => exact hg.2.1
    | c => exact hg.2.2.1
    | d => exact hg.2.2.2
    | add x y hx hy => exact hx.add_right hy
    | mul x y hx hy => exact hx.mul_right hy
  have key : ∀ w u : QuantumGroup.OqSL2 R 1, Commute u w := by
    intro w u
    induction u using QuantumGroup.OqSL2.Presented.induction_on with
    | algebraMap c => exact Algebra.commute_algebraMap_left c w
    | a => exact gen _ ⟨Commute.refl _, hab, hac, had⟩ w
    | b => exact gen _ ⟨hab.symm, Commute.refl _, hbc, hbd⟩ w
    | c => exact gen _ ⟨hac.symm, hbc.symm, Commute.refl _, hcd⟩ w
    | d => exact gen _ ⟨had.symm, hbd.symm, hcd.symm, Commute.refl _⟩ w
    | add x y hx hy => exact hx.add_left hy
    | mul x y hx hy => exact hx.mul_left hy
  exact key v u

/-- **At `q² = 1` the stated skein algebra of the bigon is commutative.**  When `r⁴ = 1` in the
ring of coefficients, any two elements of the stated skein algebra of the bigon commute.  This
holds in particular at `q = r² = 1`, where the source states that the stated skein algebra of
every surface is commutative (Corollary 2.5). -/
theorem statedSkeinAlgebra_bigon_mul_comm (hr : (r : R) ^ 4 = 1)
    (x y : statedSkeinAlgebra Bigon.orientation R r) : x * y = y * x := by
  obtain ⟨φ, -⟩ := statedSkeinAlgebra_bigon_algEquiv_oqSL2 R r
  have hq : r ^ 4 = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val, hr, Units.val_one])
  exact φ.injective (by rw [map_mul, map_mul, oqSL2_mul_comm R hq])

end Bigon

/-! ### A surface with three boundary edges: the half-plane without two boundary points -/

section ThreeEdges

open ThreeEdges

variable {R : Type*} [CommRing R] {r : Rˣ}

/-- **Which factor lies above, on a surface.**  In the stated skein module of the half-plane
without the boundary points `(0, 0)` and `(0, 3)`, over the field with nine elements `𝔽₃[i]` and
for its unit `i`, the stacking product of the class of the arc around `(0, 0)` and the class of
the arc around `(0, 3)` is not the class of the diagram in which the second arc lies above the
first: on the boundary edge between the two points, where both arcs end, the end of the first
factor is the higher one. -/
theorem mul_mk_lowArc_mk_highArc_ne_F9 (μ₁ μ₂ ν₂ ν₃ : ℤˣ) :
    StatedSkein.mul (halfPlaneOrientation.restrictOpens ThreeEdges.surface) F9 F9.i
        (StatedSkein.mk _ F9 F9.i (lowArc μ₁ μ₂)) (StatedSkein.mk _ F9 F9.i (highArc ν₂ ν₃)) ≠
      StatedSkein.mk _ F9 F9.i ((highArc ν₂ ν₃).stack (lowArc μ₁ μ₂)) := by
  rw [mul_mk_mk]
  exact StatedSanity.mk_stack_lowArc_highArc_ne F9.three_eq_zero F9.i_sq μ₁ μ₂ ν₂ ν₃

/-- **Which factor lies above, in the stated skein algebra of a surface.**  In the stated skein
algebra of the half-plane without the boundary points `(0, 0)` and `(0, 3)`, over the field with
nine elements `𝔽₃[i]` and for its unit `i`, the product of the class of the arc around `(0, 0)`
and the class of the arc around `(0, 3)` is not the class of the diagram in which the second arc
lies above the first. -/
theorem statedSkeinAlgebra_mul_ne_mk_stack_F9 (μ₁ μ₂ ν₂ ν₃ : ℤˣ)
    {x y : statedSkeinAlgebra (halfPlaneOrientation.restrictOpens ThreeEdges.surface) F9 F9.i}
    (hx : x = StatedSkein.mk _ F9 F9.i (lowArc μ₁ μ₂))
    (hy : y = StatedSkein.mk _ F9 F9.i (highArc ν₂ ν₃)) :
    x * y ≠ StatedSkein.mk _ F9 F9.i ((highArc ν₂ ν₃).stack (lowArc μ₁ μ₂)) := by
  rw [hx, hy]
  exact mul_mk_lowArc_mk_highArc_ne_F9 μ₁ μ₂ ν₂ ν₃

/-- **Two arcs with one common boundary edge do not commute at `q = -1`.**  In the half-plane
without the boundary points `(0, 0)` and `(0, 3)`, the first arc is the vertical ribbon over the
arc of parabola from `(0, -1)` to `(0, 1)` around `(0, 0)`, with the state `μ₁` on its end over
`(0, -1)`, of heights `[-1/4, 1/4]`, and the state `μ₂` on its end over `(0, 1)`, of heights
`[3/4, 5/4]`; the second arc is the vertical ribbon over the arc of parabola from `(0, 2)` to
`(0, 4)` around `(0, 3)`, with the states `ν₂` and `ν₃` on its ends.  The two arcs have one end
each on the boundary edge between the two points.  Their classes in the stated skein algebra do
not commute when `3 = 0` and `r² = -1` in a non-trivial ring of coefficients: the two products
differ by the order of the heights of these two ends. -/
theorem mk_lowArc_mul_mk_highArc_ne [Nontrivial R] (h3 : (3 : R) = 0) (hr : (r : R) ^ 2 = -1)
    (μ₁ μ₂ ν₂ ν₃ : ℤˣ) :
    (∀ p : ThreeEdges.surface × ℝ, p ∈ (lowArc μ₁ μ₂).1.1 ↔
        4 * (p.1 : EuclideanHalfSpace 2).val 0 =
            ((p.1 : EuclideanHalfSpace 2).val 1 + 1) * (1 - (p.1 : EuclideanHalfSpace 2).val 1) ∧
          |p.2 - ((p.1 : EuclideanHalfSpace 2).val 1 + 1) / 2| ≤ 1 / 4) ∧
      (∀ (l : ℤˣ) (p : ThreeEdges.surface × ℝ), p ∈ (lowArc μ₁ μ₂).1.2 l ↔
        ((p.1 : EuclideanHalfSpace 2).val 0 = 0 ∧ (p.1 : EuclideanHalfSpace 2).val 1 = -1 ∧
            |p.2| ≤ 1 / 4) ∧ μ₁ = l ∨
          ((p.1 : EuclideanHalfSpace 2).val 0 = 0 ∧ (p.1 : EuclideanHalfSpace 2).val 1 = 1 ∧
            |p.2 - 1| ≤ 1 / 4) ∧ μ₂ = l) ∧
      (∀ p : ThreeEdges.surface × ℝ, p ∈ (highArc ν₂ ν₃).1.1 ↔
        4 * (p.1 : EuclideanHalfSpace 2).val 0 =
            ((p.1 : EuclideanHalfSpace 2).val 1 - 2) * (4 - (p.1 : EuclideanHalfSpace 2).val 1) ∧
          |p.2 - ((p.1 : EuclideanHalfSpace 2).val 1 - 2) / 2| ≤ 1 / 4) ∧
      (∀ (l : ℤˣ) (p : ThreeEdges.surface × ℝ), p ∈ (highArc ν₂ ν₃).1.2 l ↔
        ((p.1 : EuclideanHalfSpace 2).val 0 = 0 ∧ (p.1 : EuclideanHalfSpace 2).val 1 = 2 ∧
            |p.2| ≤ 1 / 4) ∧ ν₂ = l ∨
          ((p.1 : EuclideanHalfSpace 2).val 0 = 0 ∧ (p.1 : EuclideanHalfSpace 2).val 1 = 4 ∧
            |p.2 - 1| ≤ 1 / 4) ∧ ν₃ = l) ∧
      (StatedSkein.mk (halfPlaneOrientation.restrictOpens ThreeEdges.surface) R r (lowArc μ₁ μ₂) :
          statedSkeinAlgebra (halfPlaneOrientation.restrictOpens ThreeEdges.surface) R r) *
          StatedSkein.mk _ R r (highArc ν₂ ν₃) ≠
        StatedSkein.mk _ R r (highArc ν₂ ν₃) * StatedSkein.mk _ R r (lowArc μ₁ μ₂) := by
  refine ⟨mem_lowArc_bands μ₁ μ₂, fun l p => mem_lowArc_ends μ₁ μ₂ l p, mem_highArc_bands ν₂ ν₃,
    fun l p => mem_highArc_ends ν₂ ν₃ l p, fun h => ?_⟩
  have h1 : StatedSkein.mk (halfPlaneOrientation.restrictOpens ThreeEdges.surface) R r
      ((lowArc μ₁ μ₂).stack (highArc ν₂ ν₃)) = StatedSkein.mk _ R r
      ((highArc ν₂ ν₃).stack (lowArc μ₁ μ₂)) :=
    ((mul_mk_mk _ R r _ _).symm.trans h).trans (mul_mk_mk _ R r _ _)
  exact StatedSanity.mk_stack_lowArc_highArc_ne h3 hr μ₁ μ₂ ν₂ ν₃ h1

/-- **The stated skein algebra of a surface is not commutative at `q = -1`.**  The surface is
the half-plane without the boundary points `(0, 0)` and `(0, 3)`, a disc without three points of
its boundary.  In the field with nine elements `𝔽₃[i]` one has `3 = 0` and `i² = -1`; for
`r = i`, where `q = -1`, the stated skein algebra of this surface is not commutative. -/
theorem statedSkeinAlgebra_threeEdges_not_commutative_F9 :
    (∀ x : EuclideanHalfSpace 2,
        x ∈ ThreeEdges.surface ↔ ¬(x.val 0 = 0 ∧ (x.val 1 = 0 ∨ x.val 1 = 3))) ∧
      (∀ x : F9, x + x + x = 0) ∧ ((F9.i : F9ˣ) : F9) ^ 2 = -1 ∧
      ¬∀ x y : statedSkeinAlgebra (halfPlaneOrientation.restrictOpens ThreeEdges.surface) F9 F9.i,
        x * y = y * x :=
  ⟨mem_surface_iff_val, fun x => by linear_combination x * F9.three_eq_zero, F9.i_sq, fun h =>
    (mk_lowArc_mul_mk_highArc_ne F9.three_eq_zero F9.i_sq 1 1 1 1).2.2.2.2 (h _ _)⟩

end ThreeEdges

/-! ### A surface with three boundary edges: the strip without a point of its right edge -/

section Triangle

open BigonTriangle

variable (R : Type*) [CommRing R] (r : Rˣ)

/-- **Two arcs with one common boundary edge commute up to `q⁻¹`.**  The surface is the strip
`[0, 1] × ℝ` without the point `(1, 1/2)` of its right edge, with the orientation of the strip.
Its boundary points are its points with first coordinate `0` or `1`, and two of them lie on the
same connected component of the boundary exactly when they have the same first coordinate and,
if this is `1`, lie on the same side of the removed point: the surface has three boundary edges,
the left edge `x = 0` and the parts `y < 1/2` and `y > 1/2` of the right edge `x = 1`.

Let `x` be the class of the upper arc and `y` the class of the lower arc in the stated skein
algebra, with the same state `s` on their ends over the left edge and any states over the right
edge.  The product `x * y`, in which the upper arc is stacked above the lower arc, is
`q⁻¹ = r⁻²` times the product `y * x`, in which the lower arc is stacked above the upper arc.
The two products differ by the order of the heights of the two ends over the left edge, the only
boundary edge which the two arcs share: an instance of the height exchange move of the sources
(Lemma 2.4) for two ends with the same state. -/
theorem statedSkeinAlgebra_mk_upperArc_mul_mk_lowerArc (s μ₀ μ₁ : ℤˣ)
    {x y : statedSkeinAlgebra BigonTriangle.orientation R r}
    (hx : x = StatedSkein.mk BigonTriangle.orientation R r (upperArc s μ₁))
    (hy : y = StatedSkein.mk BigonTriangle.orientation R r (lowerArc s μ₀)) :
    x * y = (((r ^ 2)⁻¹ : Rˣ) : R) • (y * x) ∧
      BigonTriangle.orientation = Bigon.orientation.restrictOpens BigonTriangle.surface ∧
      (∀ (a : Icc (0 : ℝ) 1) (b : ℝ),
        (a, b) ∈ BigonTriangle.surface ↔ ¬((a : ℝ) = 1 ∧ b = 1 / 2)) ∧
      (∀ (a : Icc (0 : ℝ) 1) (b : ℝ) (hz : (a, b) ∈ BigonTriangle.surface),
        (⟨(a, b), hz⟩ : BigonTriangle.surface) ∈
            ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary BigonTriangle.surface ↔
          (a : ℝ) = 0 ∨ (a : ℝ) = 1) ∧
      ∀ u ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary BigonTriangle.surface,
        ∀ v ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary BigonTriangle.surface,
          (connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary BigonTriangle.surface) u =
              connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary BigonTriangle.surface) v ↔
            ((u : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = ((v : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) ∧
              (((u : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1 →
                (1 / 2 < (u : Icc (0 : ℝ) 1 × ℝ).2 ↔ 1 / 2 < (v : Icc (0 : ℝ) 1 × ℝ).2))) := by
  refine ⟨?_, rfl, fun a b => ?_, fun a b hz => BigonTriangle.mem_boundary_iff _,
    fun u hu v hv => BigonTriangle.connectedComponentIn_eq_iff hu hv⟩
  · rw [hx, hy]
    exact BigonTriangle.mk_upperArc_mul_mk_lowerArc R r s μ₀ μ₁
  · rw [BigonTriangle.mem_surface_iff, not_and]

/-- **The two arcs and their two products, for the stacking product.**  In the strip without the
point `(1, 1/2)`, the upper arc with the states `s`, `μ₁` is the band of the points over the
level `y = 1` with heights in `[-1/4, 1/4]`, and the lower arc with the states `s`, `μ₀` is the
band over the level `y = 0` with the same heights; the ends of each arc are its points over the
left edge `x = 0`, with the state `s`, and over the right edge `x = 1`, with the state `μ₁`,
respectively `μ₀`.  So the two arcs end over the same boundary edge on the left, at the same
heights, and over two different boundary edges on the right.  The stacking product of the class
of the upper arc and the class of the lower arc is `q⁻¹ = r⁻²` times their stacking product in
the other order. -/
theorem mul_mk_upperArc_mk_lowerArc (s μ₀ μ₁ : ℤˣ) :
    StatedSkein.mul BigonTriangle.orientation R r
          (StatedSkein.mk BigonTriangle.orientation R r (upperArc s μ₁))
          (StatedSkein.mk BigonTriangle.orientation R r (lowerArc s μ₀)) =
        (((r ^ 2)⁻¹ : Rˣ) : R) •
          StatedSkein.mul BigonTriangle.orientation R r
            (StatedSkein.mk BigonTriangle.orientation R r (lowerArc s μ₀))
            (StatedSkein.mk BigonTriangle.orientation R r (upperArc s μ₁)) ∧
      ∀ (a : Icc (0 : ℝ) 1) (b h : ℝ) (hz : (a, b) ∈ BigonTriangle.surface) (l : ℤˣ),
        (((⟨(a, b), hz⟩ : BigonTriangle.surface), h) ∈ (upperArc s μ₁).1.1 ↔
            b = 1 ∧ |h| ≤ 1 / 4) ∧
          (((⟨(a, b), hz⟩ : BigonTriangle.surface), h) ∈ (upperArc s μ₁).1.2 l ↔
            b = 1 ∧ |h| ≤ 1 / 4 ∧ ((a : ℝ) = 0 ∧ s = l ∨ (a : ℝ) = 1 ∧ μ₁ = l)) ∧
          (((⟨(a, b), hz⟩ : BigonTriangle.surface), h) ∈ (lowerArc s μ₀).1.1 ↔
            b = 0 ∧ |h| ≤ 1 / 4) ∧
          (((⟨(a, b), hz⟩ : BigonTriangle.surface), h) ∈ (lowerArc s μ₀).1.2 l ↔
            b = 0 ∧ |h| ≤ 1 / 4 ∧ ((a : ℝ) = 0 ∧ s = l ∨ (a : ℝ) = 1 ∧ μ₀ = l)) := by
  refine ⟨BigonTriangle.mk_upperArc_mul_mk_lowerArc R r s μ₀ μ₁, fun a b h hz l => ⟨?_, ?_, ?_, ?_⟩⟩
  · exact BigonTriangle.mem_arcTangle_bands 1 _ _
  · rw [upperArc, BigonTriangle.mem_arcTangle_ends]
    constructor
    · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
      · exact ⟨h3, h4, Or.inl ⟨h2, h1⟩⟩
      · exact ⟨h3, h4, Or.inr ⟨h2, h1⟩⟩
    · rintro ⟨h3, h4, ⟨h2, h1⟩ | ⟨h2, h1⟩⟩
      · exact Or.inl ⟨h1, h2, h3, h4⟩
      · exact Or.inr ⟨h1, h2, h3, h4⟩
  · exact BigonTriangle.mem_arcTangle_bands 0 _ _
  · rw [lowerArc, BigonTriangle.mem_arcTangle_ends]
    constructor
    · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
      · exact ⟨h3, h4, Or.inl ⟨h2, h1⟩⟩
      · exact ⟨h3, h4, Or.inr ⟨h2, h1⟩⟩
    · rintro ⟨h3, h4, ⟨h2, h1⟩ | ⟨h2, h1⟩⟩
      · exact Or.inl ⟨h1, h2, h3, h4⟩
      · exact Or.inr ⟨h1, h2, h3, h4⟩

/-- **Only the order of the ends over the common edge enters the product.**  For any states, the
stacking product of the class of the upper arc and the class of the lower arc of the strip
without the point `(1, 1/2)` is the class of the following stated tangle `T`.  Its points are
those over the level `y = 1` whose height differs from `1 - x` by at most `1/4` and those over
the level `y = 0` whose height differs from `x` by at most `1/4`.  Over the left edge, the end of
the arc at the level `1` lies at the height `1`, above the end of the arc at the level `0`, at
the height `0`; over the right edge it lies at the height `0`, below the height `1` of the right
end of the other arc.  The two right ends lie over two different boundary edges, so their
heights are not compared: the first factor need not lie above the second there. -/
theorem exists_mk_eq_mul_mk_upperArc_mk_lowerArc (η₀ η₁ μ₀ μ₁ : ℤˣ) :
    ∃ T : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) BigonTriangle.surface,
      StatedSkein.mul BigonTriangle.orientation R r
          (StatedSkein.mk BigonTriangle.orientation R r (upperArc η₁ μ₁))
          (StatedSkein.mk BigonTriangle.orientation R r (lowerArc η₀ μ₀)) =
        StatedSkein.mk BigonTriangle.orientation R r T ∧
      ∀ (a : Icc (0 : ℝ) 1) (b h : ℝ) (hz : (a, b) ∈ BigonTriangle.surface) (l : ℤˣ),
        (((⟨(a, b), hz⟩ : BigonTriangle.surface), h) ∈ T.1.1 ↔
            b = 1 ∧ |h - (1 - a)| ≤ 1 / 4 ∨ b = 0 ∧ |h - a| ≤ 1 / 4) ∧
          (((⟨(a, b), hz⟩ : BigonTriangle.surface), h) ∈ T.1.2 l ↔
            b = 1 ∧ ((a : ℝ) = 0 ∧ |h - 1| ≤ 1 / 4 ∧ η₁ = l ∨
                (a : ℝ) = 1 ∧ |h| ≤ 1 / 4 ∧ μ₁ = l) ∨
              b = 0 ∧ ((a : ℝ) = 0 ∧ |h| ≤ 1 / 4 ∧ η₀ = l ∨
                (a : ℝ) = 1 ∧ |h - 1| ≤ 1 / 4 ∧ μ₀ = l)) := by
  refine ⟨BigonTriangle.pairTangle ![0, 1] Bigon.separated_flat₂ ![1, 0]
    (Bigon.endLabels ![η₀, η₁] ![μ₀, μ₁]),
    BigonTriangle.mk_upperArc_mul_mk_lowerArc_eq_mk R r η₀ η₁ μ₀ μ₁ ![1, 0],
    fun a b h hz l => ⟨?_, ?_⟩⟩
  · rw [BigonTriangle.mem_pairTangle_bands, Fin.exists_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, zero_add, one_mul, zero_sub,
      neg_one_mul, ← sub_eq_add_neg]
    exact or_comm
  · rw [BigonTriangle.mem_pairTangle_ends, Fin.exists_fin_two]
    simp only [Bigon.endLabels, Matrix.cons_val_zero, Matrix.cons_val_one, cond_false, cond_true,
      sub_zero]
    tauto

variable {R} {r}

/-- **The two arcs commute at `q = 1`, for the stacking product.**  When `r² = 1` in the ring of
coefficients, the stacking products of the class of the upper arc and the class of the lower arc
in the two orders are equal, for the same state on the left edge and any states on the right: an
instance of relation (17) of the source (Lemma 2.4 (b)), by which at `q = 1` the order of the
heights of two ends on a boundary edge does not matter. -/
theorem mul_mk_upperArc_mk_lowerArc_of_sq_eq_one (hr : (r : R) ^ 2 = 1) (s μ₀ μ₁ : ℤˣ) :
    StatedSkein.mul BigonTriangle.orientation R r
        (StatedSkein.mk BigonTriangle.orientation R r (upperArc s μ₁))
        (StatedSkein.mk BigonTriangle.orientation R r (lowerArc s μ₀)) =
      StatedSkein.mul BigonTriangle.orientation R r
        (StatedSkein.mk BigonTriangle.orientation R r (lowerArc s μ₀))
        (StatedSkein.mk BigonTriangle.orientation R r (upperArc s μ₁)) := by
  have hq : (((r ^ 2)⁻¹ : Rˣ) : R) = 1 := by
    have h1 : r ^ 2 = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val, hr, Units.val_one])
    rw [h1, inv_one, Units.val_one]
  rw [(mul_mk_upperArc_mk_lowerArc R r s μ₀ μ₁).1, hq, one_smul]

/-- **The two arcs have opposite products at `q = -1`, for the stacking product.**  When
`r² = -1` in the ring of coefficients, the stacking product of the class of the upper arc and the
class of the lower arc, with the same state on the left edge and any states on the right, is the
opposite of their stacking product in the other order. -/
theorem mul_mk_upperArc_mk_lowerArc_of_sq_eq_neg_one (hr : (r : R) ^ 2 = -1) (s μ₀ μ₁ : ℤˣ) :
    StatedSkein.mul BigonTriangle.orientation R r
        (StatedSkein.mk BigonTriangle.orientation R r (upperArc s μ₁))
        (StatedSkein.mk BigonTriangle.orientation R r (lowerArc s μ₀)) =
      -StatedSkein.mul BigonTriangle.orientation R r
        (StatedSkein.mk BigonTriangle.orientation R r (lowerArc s μ₀))
        (StatedSkein.mk BigonTriangle.orientation R r (upperArc s μ₁)) := by
  have hq : (((r ^ 2)⁻¹ : Rˣ) : R) = -1 := by
    have h1 : r ^ 2 = -1 := Units.ext (by rw [Units.val_pow_eq_pow_val, hr, Units.val_neg,
      Units.val_one])
    rw [h1, inv_neg, inv_one, Units.val_neg, Units.val_one]
  rw [(mul_mk_upperArc_mk_lowerArc R r s μ₀ μ₁).1, hq, neg_one_smul]

/-- **Commutation at `q = 1` in the stated skein algebra of the strip without a point.**  When
`r² = 1` in the ring of coefficients, the class `x` of the upper arc and the class `y` of the
lower arc, with the same state on the left edge and any states on the right, commute in the
stated skein algebra, and so do any two elements of the subalgebra which `x` and `y` generate. -/
theorem statedSkeinAlgebra_commute_of_sq_eq_one (hr : (r : R) ^ 2 = 1) (s μ₀ μ₁ : ℤˣ)
    {x y : statedSkeinAlgebra BigonTriangle.orientation R r}
    (hx : x = StatedSkein.mk BigonTriangle.orientation R r (upperArc s μ₁))
    (hy : y = StatedSkein.mk BigonTriangle.orientation R r (lowerArc s μ₀)) :
    x * y = y * x ∧
      ∀ a ∈ Algebra.adjoin R {x, y}, ∀ b ∈ Algebra.adjoin R {x, y}, a * b = b * a := by
  have hxy : x * y = y * x := by
    rw [hx, hy]
    exact mul_mk_upperArc_mk_lowerArc_of_sq_eq_one hr s μ₀ μ₁
  refine ⟨hxy, fun a ha b hb => ?_⟩
  have hcomm : ∀ u ∈ ({x, y} : Set (statedSkeinAlgebra BigonTriangle.orientation R r)),
      ∀ v ∈ ({x, y} : Set (statedSkeinAlgebra BigonTriangle.orientation R r)), u * v = v * u := by
    rintro u (rfl | rfl) v (rfl | rfl)
    · rfl
    · exact hxy
    · exact hxy.symm
    · rfl
  have := Algebra.isMulCommutative_adjoin R hcomm
  exact congrArg Subtype.val (mul_comm' (⟨a, ha⟩ : Algebra.adjoin R {x, y}) ⟨b, hb⟩)

/-- **Opposite products at `q = -1` in the stated skein algebra of the strip without a point.**
When `r² = -1` in the ring of coefficients, the product `x * y` of the class `x` of the upper arc
and the class `y` of the lower arc, with the same state on the left edge and any states on the
right, is `-(y * x)`. -/
theorem statedSkeinAlgebra_mul_eq_neg_mul_of_sq_eq_neg_one (hr : (r : R) ^ 2 = -1)
    (s μ₀ μ₁ : ℤˣ) {x y : statedSkeinAlgebra BigonTriangle.orientation R r}
    (hx : x = StatedSkein.mk BigonTriangle.orientation R r (upperArc s μ₁))
    (hy : y = StatedSkein.mk BigonTriangle.orientation R r (lowerArc s μ₀)) :
    x * y = -(y * x) := by
  rw [hx, hy]
  exact mul_mk_upperArc_mk_lowerArc_of_sq_eq_neg_one hr s μ₀ μ₁

end Triangle

section Further

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (R : Type*) [CommRing R] (r : Rˣ)

/-! ### The stated skein algebra: spanning classes and uniqueness of the product -/

/-- Every element of the stated skein algebra is a linear combination of classes of stated
tangles. -/
theorem statedSkeinAlgebra_mem_span (x : statedSkeinAlgebra o R r) :
    x ∈ Submodule.span R (Set.range (StatedSkein.mk o R r)) := by
  rw [StatedSkein.span_range_mk]
  trivial

/-- In the stated skein algebra the product of the class of a stated tangle `T₁` and the class of
a stated tangle `T₂` is the class of `T₁` stacked above `T₂`. -/
theorem statedSkeinAlgebra_mul_eq_mk_stack {x y : statedSkeinAlgebra o R r}
    {T₁ T₂ : StatedSurfaceTangle I S} (hx : x = StatedSkein.mk o R r T₁)
    (hy : y = StatedSkein.mk o R r T₂) : x * y = StatedSkein.mk o R r (T₁.stack T₂) := by
  rw [hx, hy]
  exact mul_mk_mk o R r T₁ T₂

/-- **The product of the stated skein algebra is the only bilinear product given by stacking.**
A bilinear map on the stated skein algebra that sends the classes of two stated tangles to the
class of the first stacked above the second is the product of the algebra. -/
theorem statedSkeinAlgebra_mul_unique
    (m : statedSkeinAlgebra o R r →ₗ[R] statedSkeinAlgebra o R r →ₗ[R] statedSkeinAlgebra o R r)
    (hm : ∀ T₁ T₂ : StatedSurfaceTangle I S,
      m (StatedSkein.mk o R r T₁) (StatedSkein.mk o R r T₂) = StatedSkein.mk o R r (T₁.stack T₂))
    (x y : statedSkeinAlgebra o R r) : m x y = x * y := by
  have h : m = StatedSkein.mul o R r := by
    refine StatedSkein.linearMap_ext o R r fun T₁ => ?_
    refine StatedSkein.linearMap_ext o R r fun T₂ => ?_
    rw [hm]
    exact (mul_mk_mk o R r T₁ T₂).symm
  rw [h]
  rfl

/-- **The reflection is an anti-isomorphism.**  For an oriented Hausdorff surface there is an
isomorphism of the stated skein algebra at `r` with the opposite of the stated skein algebra at
`r⁻¹` which sends the class of a stated tangle to the class of its image under
`(x, h) ↦ (x, -h)`, every end keeping its state.  In particular the product of two classes goes
to the product of their images in the opposite order. -/
theorem statedSkeinAlgebra_reflect_antiEquiv [T2Space S] :
    ∃ F : statedSkeinAlgebra o R r ≃ₗ[R] statedSkeinAlgebra o R r⁻¹,
      (∀ T T' : StatedSurfaceTangle I S, T'.1.1 = (fun p => (p.1, -p.2)) '' T.1.1 →
        (∀ l, T'.1.2 l = (fun p => (p.1, -p.2)) '' T.1.2 l) →
        F (StatedSkein.mk o R r T) = StatedSkein.mk o R r⁻¹ T') ∧
      F 1 = 1 ∧ (∀ x y, F (x * y) = F y * F x) ∧
      ∀ x y : StatedSkein o R r,
        F (StatedSkein.mul o R r x y) = StatedSkein.mul o R r⁻¹ (F y) (F x) := by
  obtain ⟨F, h1, h2, h3⟩ := StatedSkein.exists_reflectEquiv o R r
  refine ⟨F, fun T T' hT hT' => ?_, h2, h3, h3⟩
  rw [show T' = T.reflect from Subtype.ext (Prod.ext hT (funext hT'))]
  exact h1 T

/-- **Tangles far from each other commute.**  The classes of two stated tangles whose
projections to the surface are disjoint and whose ends lie over different boundary components
commute in the stated skein algebra. -/
theorem statedSkeinAlgebra_commute_of_disjoint {T U : StatedSurfaceTangle I S}
    (hd : Disjoint (Prod.fst '' T.1.1) (Prod.fst '' U.1.1))
    (hends : ∀ p ∈ T.1.1, ∀ q ∈ U.1.1, p ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) →
      q ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) →
      connectedComponentIn (I.boundary S) p.1 ≠ connectedComponentIn (I.boundary S) q.1) :
    StatedSkein.mul o R r (StatedSkein.mk o R r T) (StatedSkein.mk o R r U) =
      StatedSkein.mul o R r (StatedSkein.mk o R r U) (StatedSkein.mk o R r T) := by
  rw [mul_mk_mk, mul_mk_mk]
  exact StatedSkein.mk_eq_of_isotopic (StatedTangle.stack_comm_isotopic_of_ends T U hd hends)

end Further

/-! ### Commutativity at `q = 1` -/

section AtOne

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- **At `q = 1` the stated skein algebra of a surface without boundary is commutative.**  For
every Hausdorff surface without boundary, over the complex numbers, any two elements of the
stated skein algebra commute when `r² = 1`. -/
theorem statedSkeinAlgebra_mul_comm_of_sq_eq_one [T2Space S]
    (o : Manifold.Orientation (𝓡∂ 2) S) (hb : (𝓡∂ 2).boundary S = ∅) {r : ℂˣ}
    (hr : (r : ℂ) ^ 2 = 1) (x y : StatedSkein o ℂ r) :
    StatedSkein.mul o ℂ r x y = StatedSkein.mul o ℂ r y x := by
  have : BoundarylessManifold (𝓡∂ 2) S := ModelWithCorners.Boundaryless.iff_boundary_eq_empty.1 hb
  obtain ⟨B, hB, -⟩ := exists_algHom_bijective_skeinModule_coarseStatedSkein o ℂ (r ^ 2)
  obtain ⟨x', rfl⟩ := StatedSanity.ofTangleSkein_surjective o ℂ r x
  obtain ⟨y', rfl⟩ := StatedSanity.ofTangleSkein_surjective o ℂ r y
  obtain ⟨u, rfl⟩ := hB.2 x'
  obtain ⟨v, rfl⟩ := hB.2 y'
  rw [← ofTangleSkein_mul, ← ofTangleSkein_mul]
  have h : (B u * B v : CoarseStatedSkein o ℂ (r ^ 2)) = B v * B u := by
    rw [← map_mul, ← map_mul, SkeinAlgebra.mul_comm_of_sq_eq_one o (r ^ 2) finrank_euclideanSpace_fin
      (by rw [Units.val_pow_eq_pow_val, hr, one_pow]) u v]
  exact congrArg (StatedSkein.ofTangleSkein o ℂ r) h

end AtOne

/-! ### The stated skein algebra by generators and relations -/

section Presentation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (R : Type*) [CommRing R] (r : Rˣ)

/-- The defining relations of the stated skein algebra, for a map `f` from the stated tangles of
the surface to a module over the ring of coefficients: `f` takes the same value on isotopic
tangles; it satisfies the skein relation with the coefficients `q = r²` and `q⁻¹`, and the
trivial loop relation with the coefficient `-(q² + q⁻²)`; a trivial arc at the boundary whose
higher end has the state `+` and whose lower end has the state `-` costs the factor
`q^(-1/2) = r⁻¹`, and a trivial arc with two equal states gives zero; and an exchange of the
states `-` above `+` of two consecutive ends is paid by the coefficients `q² = r⁴` and
`q^(-1/2) = r⁻¹`. -/
def RespectsRelations {M : Type*} [AddCommGroup M] [Module R M]
    (f : StatedSurfaceTangle I S → M) : Prop :=
  (∀ T T' : StatedSurfaceTangle I S, T.IsotopicB T' → f T = f T') ∧
  (∀ Tp T0 Ti : StatedSurfaceTangle I S, StatedTangle.IsSkeinTriple o Tp T0 Ti →
    f Tp = ((r ^ 2 : Rˣ) : R) • f T0 + (((r ^ 2)⁻¹ : Rˣ) : R) • f Ti) ∧
  (∀ T T' : StatedSurfaceTangle I S, StatedTangle.IsTrivialLoopUnion o T T' →
    f T' = -((((r ^ 2 : Rˣ) : R) * ((r ^ 2 : Rˣ) : R) +
      (((r ^ 2)⁻¹ : Rˣ) : R) * (((r ^ 2)⁻¹ : Rˣ) : R)) • f T)) ∧
  (∀ T T' : StatedSurfaceTangle I S, StatedTangle.IsTrivialArcUnion o 1 (-1) T T' →
    f T' = ((r⁻¹ : Rˣ) : R) • f T) ∧
  (∀ T T' : StatedSurfaceTangle I S, StatedTangle.IsTrivialArcUnion o 1 1 T T' ∨
    StatedTangle.IsTrivialArcUnion o (-1) (-1) T T' → f T' = 0) ∧
  ∀ T₁ T₂ T₃ : StatedSurfaceTangle I S, StatedTangle.IsStateExchange o (-1) 1 T₁ T₂ T₃ →
    f T₁ = ((r ^ 4 : Rˣ) : R) • f T₂ + ((r⁻¹ : Rˣ) : R) • f T₃

/-- **The classes of stated tangles satisfy the defining relations.**  For every linear map `F`
from the stated skein algebra to a module, the map that sends a stated tangle `T` to the value
of `F` on the class of `T` satisfies the defining relations; for the identity map these are the
relations between the classes themselves. -/
theorem statedSkeinAlgebra_respectsRelations {M : Type*} [AddCommGroup M] [Module R M]
    (F : statedSkeinAlgebra o R r →ₗ[R] M) :
    RespectsRelations o R r fun T => F (StatedSkein.mk o R r T) :=
  ⟨fun _ _ h => congrArg F (StatedSanity.mk_eq_of_isotopic o R r h),
    fun _ _ _ h => (congrArg F (StatedSanity.mk_skeinTriple o R r h)).trans
      (by rw [map_add, map_smul, map_smul]),
    fun _ _ h => (congrArg F (StatedSanity.mk_trivialLoop o R r h)).trans
      (by rw [map_neg, map_smul]),
    fun _ _ h => (congrArg F (StatedSanity.mk_trivialArc_pos_neg o R r h)).trans
      (by rw [map_smul]),
    fun _ _ h => (congrArg F (h.elim (StatedSanity.mk_trivialArc_pos_pos o R r)
      (StatedSanity.mk_trivialArc_neg_neg o R r))).trans (map_zero F),
    fun _ _ _ h => (congrArg F (StatedSanity.mk_stateExchange o R r h)).trans
      (by rw [map_add, map_smul, map_smul])⟩

/-- **The stated skein algebra is the module presented by the stated tangles and the defining
relations.**  A map from the stated tangles of the surface to a module that satisfies the
defining relations factors through the classes of the tangles by exactly one linear map on the
stated skein algebra. -/
theorem statedSkeinAlgebra_existsUnique_linearMap {M : Type*} [AddCommGroup M] [Module R M]
    (f : StatedSurfaceTangle I S → M) (hf : RespectsRelations o R r f) :
    ∃! F : statedSkeinAlgebra o R r →ₗ[R] M, ∀ T, F (StatedSkein.mk o R r T) = f T := by
  obtain ⟨hiso, hskein, hloop, harc, hsame, hexch⟩ := hf
  obtain ⟨F, hF⟩ := StatedSkein.exists_lift o R r f hiso hskein hloop harc hsame hexch
  exact ⟨F, hF, fun G hG => StatedSkein.linearMap_ext o R r fun T => (hG T).trans (hF T).symm⟩

/-- **The fourth trivial arc.**  In the stated skein algebra of any surface, the class of a
stated tangle `T` together with a trivial arc at the boundary whose higher end has the state `-`
and whose lower end has the state `+` is the scalar `-q^(-5/2) = -r⁻⁵` times the class of `T`.
This value is not among the defining relations: it follows from the state exchange relation,
the trivial loop relation and the trivial arc with the states `(+, -)`. -/
theorem statedSkeinAlgebra_mk_trivialArc_neg_pos {T T' : StatedSurfaceTangle I S}
    (h : StatedTangle.IsTrivialArcUnion o (-1) 1 T T') :
    StatedSkein.mk o R r T' =
      algebraMap R (statedSkeinAlgebra o R r) (-(((r ^ 5)⁻¹ : Rˣ) : R)) *
        StatedSkein.mk o R r T := by
  rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, neg_smul]
  exact StatedSanity.mk_trivialArc_neg_pos R r h

/-- **Outside dimension two there are no relations.**  The relations of the stated skein algebra
are pictures in charts of a surface.  If the manifold `S` does not have dimension two, the
classes of stated tangles with pairwise different isotopy classes are linearly independent in
the stated skein algebra, which is then the free module on the isotopy classes with the stacking
product. -/
theorem statedSkeinAlgebra_linearIndependent_of_finrank_ne (h : Module.finrank ℝ E ≠ 2)
    {ι : Type*} (T : ι → StatedSurfaceTangle I S)
    (hT : Function.Injective fun i => (Quot.mk _ (T i) : StatedTangle.Class I (I.boundary S) ℤˣ))
    {v : ι → statedSkeinAlgebra o R r} (hv : ∀ i, v i = StatedSkein.mk o R r (T i)) :
    LinearIndependent R v := by
  have hker : LinearMap.ker (statedSkeinSubmodule o R r).mkQ = ⊥ := by
    rw [Submodule.ker_mkQ]
    exact StatedSanity.statedSkeinSubmodule_eq_bot_of_finrank_ne o R r h
  have hv' : v = fun i => StatedSkein.mk o R r (T i) := funext hv
  rw [hv']
  exact ((Finsupp.basisSingleOne (R := R)).linearIndependent.map' _ hker).comp _ hT

end Presentation

/-! ### A closed boundary component -/

section ClosedBoundary

variable (R : Type*) [CommRing R] (r : Rˣ)

/-- **A closed boundary component makes the algebra small** (Remark 2.2 of the source).  The
surface is the closed annulus `[0, 1] × Circle` without the points `(1, 1)` and `(1, -1)` of its
outer circle; all points of its inner circle `{0} × Circle` lie on one connected component of
the boundary, which is a closed curve.  Let `x` be the class of the two radial arcs
`StatedSanity.radialArcs`, with both ends on the inner circle in the same state.  In the stated
skein algebra `x` is killed by the scalar `q² - 1 = r⁴ - 1`, and so `x = 0` whenever this scalar
is invertible. -/
theorem statedSkeinAlgebra_closedBoundary (s μ₀ μ₁ : ℤˣ)
    {x : statedSkeinAlgebra PuncturedAnnulus.orientation R r}
    (hx : x = StatedSkein.mk PuncturedAnnulus.orientation R r (StatedSanity.radialArcs s μ₀ μ₁)) :
    (∀ (a : Icc (0 : ℝ) 1) (w : Circle),
        (a, w) ∈ PuncturedAnnulus.surface ↔ ¬((a : ℝ) = 1 ∧ (w = 1 ∨ w = -1))) ∧
      (∀ (w w' : Circle) (hz : (⊥, w) ∈ PuncturedAnnulus.surface)
        (hz' : (⊥, w') ∈ PuncturedAnnulus.surface),
        connectedComponentIn (((𝓡∂ 1).prod (𝓡 1)).boundary PuncturedAnnulus.surface)
            ⟨(⊥, w), hz⟩ =
          connectedComponentIn (((𝓡∂ 1).prod (𝓡 1)).boundary PuncturedAnnulus.surface)
            ⟨(⊥, w'), hz'⟩) ∧
      algebraMap R (statedSkeinAlgebra PuncturedAnnulus.orientation R r) ((r : R) ^ 4 - 1) * x =
        0 ∧
      (IsUnit ((r : R) ^ 4 - 1) → x = 0) := by
  refine ⟨(StatedSanity.mk_radialArcs R r s μ₀ μ₁).2.1,
    (StatedSanity.mk_radialArcs R r s μ₀ μ₁).2.2.1, ?_, fun hr => ?_⟩
  · rw [hx, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    exact (StatedSanity.mk_radialArcs R r s μ₀ μ₁).1
  · rw [hx]
    exact StatedSanity.mk_radialArcs_eq_zero R r hr s μ₀ μ₁

end ClosedBoundary

/-! ### A disjoint union of two surfaces -/

section DisjointUnion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S₁ : Type*} [TopologicalSpace S₁] [ChartedSpace H S₁] [IsManifold I ∞ S₁]
  {S₂ : Type*} [TopologicalSpace S₂] [ChartedSpace H S₂] [IsManifold I ∞ S₂]
  [Nonempty S₁] [Nonempty S₂]

omit [FiniteDimensional ℝ E] [Nonempty S₁] [Nonempty S₂] in
/-- In a disjoint union of two surfaces, the stack of two unions of a tangle of the first
surface and a tangle of the second is the union of the two stacks. -/
theorem stack_union_eq {T₁ T₁' : StatedSurfaceTangle I S₁} {T₂ T₂' : StatedSurfaceTangle I S₂}
    {T T' : StatedSurfaceTangle I (S₁ ⊕ S₂)}
    (hT : T.1.1 = Prod.map Sum.inl (id : ℝ → ℝ) '' T₁.1.1 ∪
      Prod.map Sum.inr (id : ℝ → ℝ) '' T₂.1.1)
    (hTe : ∀ l, T.1.2 l = Prod.map Sum.inl (id : ℝ → ℝ) '' T₁.1.2 l ∪
      Prod.map Sum.inr (id : ℝ → ℝ) '' T₂.1.2 l)
    (hT' : T'.1.1 = Prod.map Sum.inl (id : ℝ → ℝ) '' T₁'.1.1 ∪
      Prod.map Sum.inr (id : ℝ → ℝ) '' T₂'.1.1)
    (hTe' : ∀ l, T'.1.2 l = Prod.map Sum.inl (id : ℝ → ℝ) '' T₁'.1.2 l ∪
      Prod.map Sum.inr (id : ℝ → ℝ) '' T₂'.1.2 l) :
    (T.stack T').1.1 = Prod.map Sum.inl (id : ℝ → ℝ) '' (T₁.stack T₁').1.1 ∪
        Prod.map Sum.inr (id : ℝ → ℝ) '' (T₂.stack T₂').1.1 ∧
      ∀ l, (T.stack T').1.2 l = Prod.map Sum.inl (id : ℝ → ℝ) '' (T₁.stack T₁').1.2 l ∪
        Prod.map Sum.inr (id : ℝ → ℝ) '' (T₂.stack T₂').1.2 l := by
  have key : ∀ (A A' : Set ((S₁ ⊕ S₂) × ℝ)) (B₁ B₁' : Set (S₁ × ℝ)) (B₂ B₂' : Set (S₂ × ℝ)),
      A = Prod.map Sum.inl (id : ℝ → ℝ) '' B₁ ∪ Prod.map Sum.inr (id : ℝ → ℝ) '' B₂ →
      A' = Prod.map Sum.inl (id : ℝ → ℝ) '' B₁' ∪ Prod.map Sum.inr (id : ℝ → ℝ) '' B₂' →
      Prod.map id Height.up '' A ∪ Prod.map id Height.down '' A' =
        Prod.map Sum.inl (id : ℝ → ℝ) ''
            (Prod.map id Height.up '' B₁ ∪ Prod.map id Height.down '' B₁') ∪
          Prod.map Sum.inr (id : ℝ → ℝ) ''
            (Prod.map id Height.up '' B₂ ∪ Prod.map id Height.down '' B₂') := by
    rintro A A' B₁ B₁' B₂ B₂' rfl rfl
    simp only [image_union, image_image]
    exact union_union_union_comm _ _ _ _
  exact ⟨key _ _ _ _ _ _ hT hT', fun l => key _ _ _ _ _ _ (hTe l) (hTe' l)⟩

/-- **The stated skein algebra of a disjoint union is the tensor product** (isomorphism (14) of
the source).  For two surfaces `S₁` and `S₂` there is an isomorphism of algebras from the tensor
product of their stated skein algebras onto the stated skein algebra of the disjoint union
`S₁ ⊕ S₂`, under which the tensor of the classes of two stated tangles `T₁` and `T₂` goes to the
class of their union, the stated tangle of `S₁ ⊕ S₂` whose points and ends are those of `T₁`
over `S₁` and those of `T₂` over `S₂`. -/
theorem statedSkeinAlgebra_sum_algEquiv (o₁ : Manifold.Orientation I S₁)
    (o₂ : Manifold.Orientation I S₂) (R : Type*) [CommRing R] (r : Rˣ) :
    ∃ e : (statedSkeinAlgebra o₁ R r ⊗[R] statedSkeinAlgebra o₂ R r) ≃ₐ[R]
        statedSkeinAlgebra (o₁.sum o₂) R r,
      ∀ (T₁ : StatedSurfaceTangle I S₁) (T₂ : StatedSurfaceTangle I S₂)
        (T : StatedSurfaceTangle I (S₁ ⊕ S₂)),
        T.1.1 = Prod.map Sum.inl (id : ℝ → ℝ) '' T₁.1.1 ∪
          Prod.map Sum.inr (id : ℝ → ℝ) '' T₂.1.1 →
        (∀ l, T.1.2 l = Prod.map Sum.inl (id : ℝ → ℝ) '' T₁.1.2 l ∪
          Prod.map Sum.inr (id : ℝ → ℝ) '' T₂.1.2 l) →
        e (StatedSkein.mk o₁ R r T₁ ⊗ₜ[R] StatedSkein.mk o₂ R r T₂) =
          StatedSkein.mk (o₁.sum o₂) R r T := by
  obtain ⟨e, he⟩ := StatedSkein.exists_linearEquiv_sum o₁ o₂ R r
  have hmk : ∀ (T₁ T₁' : StatedSurfaceTangle I S₁) (T₂ T₂' : StatedSurfaceTangle I S₂),
      e ((StatedSkein.mk o₁ R r T₁ * StatedSkein.mk o₁ R r T₁') ⊗ₜ[R]
          (StatedSkein.mk o₂ R r T₂ * StatedSkein.mk o₂ R r T₂')) =
        e (StatedSkein.mk o₁ R r T₁ ⊗ₜ[R] StatedSkein.mk o₂ R r T₂) *
          e (StatedSkein.mk o₁ R r T₁' ⊗ₜ[R] StatedSkein.mk o₂ R r T₂') := by
    intro T₁ T₁' T₂ T₂'
    obtain ⟨T, hT, hTe⟩ := StatedTangle.exists_sum_union_boundary o₁ o₂ T₁ T₂
    obtain ⟨T', hT', hTe'⟩ := StatedTangle.exists_sum_union_boundary o₁ o₂ T₁' T₂'
    obtain ⟨h1, h2⟩ := stack_union_eq hT hTe hT' hTe'
    rw [he T₁ T₂ T hT hTe, he T₁' T₂' T' hT' hTe', StatedSkein.mk_mul_mk, StatedSkein.mk_mul_mk,
      StatedSkein.mk_mul_mk, he _ _ (T.stack T') h1 h2]
  have hmul : ∀ (a₁ a₂ : StatedSkein o₁ R r) (b₁ b₂ : StatedSkein o₂ R r),
      e ((a₁ * a₂) ⊗ₜ[R] (b₁ * b₂)) = e (a₁ ⊗ₜ[R] b₁) * e (a₂ ⊗ₜ[R] b₂) := by
    intro a₁ a₂ b₁ b₂
    induction a₁ using StatedSkein.induction_on o₁ R r with
    | hzero => simp
    | hadd x y hx hy => simp only [add_mul, TensorProduct.add_tmul, map_add, hx, hy]
    | hsmul c x hx =>
      rw [smul_mul_assoc, ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul', map_smul,
        map_smul, smul_mul_assoc, hx]
    | hmk T₁ =>
      induction a₂ using StatedSkein.induction_on o₁ R r with
      | hzero => simp
      | hadd x y hx hy => simp only [mul_add, TensorProduct.add_tmul, map_add, hx, hy]
      | hsmul c x hx =>
        rw [mul_smul_comm, ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul', map_smul,
          map_smul, mul_smul_comm, hx]
      | hmk T₁' =>
        induction b₁ using StatedSkein.induction_on o₂ R r with
        | hzero => simp
        | hadd x y hx hy => simp only [add_mul, TensorProduct.tmul_add, map_add, hx, hy]
        | hsmul c x hx =>
          rw [smul_mul_assoc, TensorProduct.tmul_smul, TensorProduct.tmul_smul, map_smul,
            map_smul, smul_mul_assoc, hx]
        | hmk T₂ =>
          induction b₂ using StatedSkein.induction_on o₂ R r with
          | hzero => simp
          | hadd x y hx hy => simp only [mul_add, TensorProduct.tmul_add, map_add, hx, hy]
          | hsmul c x hx =>
            rw [mul_smul_comm, TensorProduct.tmul_smul, TensorProduct.tmul_smul, map_smul,
              map_smul, mul_smul_comm, hx]
          | hmk T₂' => exact hmk T₁ T₁' T₂ T₂'
  have hone : e ((1 : StatedSkein o₁ R r) ⊗ₜ[R] (1 : StatedSkein o₂ R r)) = 1 :=
    he (StatedTangle.empty I (I.boundary S₁) ℤˣ) (StatedTangle.empty I (I.boundary S₂) ℤˣ)
      (StatedTangle.empty I (I.boundary (S₁ ⊕ S₂)) ℤˣ) (by simp [StatedTangle.empty])
      (fun l => by simp [StatedTangle.empty])
  exact ⟨Algebra.TensorProduct.algEquivOfLinearEquivTensorProduct e hmul hone, he⟩

end DisjointUnion

/-- The stated skein algebra of the manifold `EuclideanHalfSpace 2 × ℝ` over a nonzero ring is
not the zero algebra. -/
theorem statedSkeinAlgebra_nontrivial (R : Type*) [CommRing R] (r : Rˣ) [Nontrivial R] :
    Nontrivial (statedSkeinAlgebra (thickenedOrientation halfPlaneOrientation) R r) := by
  obtain ⟨x, y, hxy⟩ := statedSkeinAlgebra_not_commutative R r
  exact ⟨x * y, y * x, hxy⟩

end Skein.StatedAlgebraSanity
