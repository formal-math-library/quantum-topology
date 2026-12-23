/-
Tests and examples for the Kauffman skein algebra of a surface with boundary.
-/
import Canon.Skein.BonahonWongSkeinAlgebra
import Canon.Skein.TangleRelations.Sanity
import Canon.Lemmas.Skein.TangleAlgebra
import Canon.Lemmas.Skein.TangleEndOrder
import Canon.Lemmas.Skein.StackAbove
import Canon.Lemmas.Skein.BigonTriangleEdgePairing

/-!
# Tests for `Skein.BonahonWongSkeinAlgebra`

* The link with the skein module of tangles.  A linear bijection from the algebra to
  `Skein.TangleSkein`, for the boundary as end locus and no states, sends the class of every
  tangle to its class there and the product to the stacking product with the factors exchanged.
* The relations.  Isotopic tangles have the same class; `[K₁] = A⁻¹ [K₀] + A [K∞]` for every
  Kauffman triple; `[K ⊔ O] = -(A² + A⁻²) [K]` for every union with a trivial loop; the classes
  of tangles span the algebra, and a function on tangles which respects isotopy and the two
  relations factors through the class map by exactly one linear map.
* The product.  `[K₁] [K₂]` is the class of `K₁` moved to the negative heights together with
  `K₂` moved to the positive heights; when `K₁` lies below `K₂` it is the class of their union;
  the unit is the class of the empty tangle and the scalars are its multiples.
* What fails.  The algebra is not zero and a tangle with an end is not a scalar when
  `A + A⁻¹ = 1`: there is a homomorphism of algebras to the coefficients with the value `1` on
  every tangle.  At a primitive twelfth root of unity no Kauffman triple of the thickened plane
  satisfies the relation with the coefficients `A⁻¹` and `A` exchanged.
* The order of the factors.  In the ideal triangle, over the integers modulo `3` at `A = -1`,
  two arcs `K₀`, `K₁` which leave the same edge satisfy `[K₀] [K₁] = [U]` for the tangle `U` made
  of `K₀` and of `K₁` raised above it, and `[K₁] [K₀] ≠ [U]`: the algebra is not commutative.
* Examples over the complex numbers.  In the half-plane, a closed disc without a boundary point,
  the trivial loop around the point `(1, 0)` is the scalar `-(A² + A⁻²)`, and at
  `A = 1/2 + (√3/2) i` the arc from the boundary point `(0, 0)` to the boundary point `(0, 1)`
  is not a scalar and its square is not zero.  In the plane, at `A = √3/2 + (1/2) i`, there is a
  Kauffman triple; it satisfies the relation and not the exchanged one.
* The framing.  In the plane, a ribbon along a round circle which makes one full right-handed
  turn about it is `-A³` times the flat annulus, over every ring of coefficients.
-/

namespace Skein.BonahonWongSkeinAlgebraSanity

open scoped Manifold ContDiff
open Set Skein.TangleRelationsSanity

noncomputable section

/-! ### On every surface -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (k : Type*) [CommRing k] (A : kˣ)

/-- **The link with the skein module of tangles.**  There is a linear bijection from the algebra
to the skein module of tangles with ends over the boundary and without states which sends the
class of every tangle to its class there, and the product of two elements to the stacking
product `Skein.TangleSkein.mul` of their images with the two factors exchanged. -/
theorem exists_linearEquiv_tangleSkein :
    ∃ e : BonahonWongSkeinAlgebra o k A ≃ₗ[k] TangleSkein o (I.boundary S) Unit k A,
      (∀ K : StatedTangle I (I.boundary S) Unit,
        e (BonahonWongSkeinAlgebra.mk o k A K) = TangleSkein.mk o (I.boundary S) Unit k A K) ∧
      ∀ x y : BonahonWongSkeinAlgebra o k A,
        e (x * y) = TangleSkein.mul o (I.boundary S) Unit k A (e y) (e x) :=
  ⟨(MulOpposite.opLinearEquiv k).symm, fun _ => rfl, fun _ _ => rfl⟩

/-- Isotopic tangles have the same class in the algebra. -/
theorem mk_eq_mk_of_isotopic {K K' : StatedTangle I (I.boundary S) Unit} (h : K.IsotopicB K') :
    BonahonWongSkeinAlgebra.mk o k A K = BonahonWongSkeinAlgebra.mk o k A K' :=
  congrArg MulOpposite.op (mk_eq_of_isotopic o k A h)

/-- The relation of Kauffman triples: `[K₁] = A⁻¹ [K₀] + A [K∞]`, where `K₁` is the crossing,
`K∞` the smoothing which merges the two regions that the upper strand sweeps when it turns
counterclockwise onto the lower one, and `K₀` the other smoothing. -/
theorem mk_eq_of_kauffmanTriple {K₁ Kinf K₀ : StatedTangle I (I.boundary S) Unit}
    (h : StatedTangle.IsSkeinTriple o K₁ Kinf K₀) :
    BonahonWongSkeinAlgebra.mk o k A K₁ =
      ((A⁻¹ : kˣ) : k) • BonahonWongSkeinAlgebra.mk o k A K₀ +
        (A : k) • BonahonWongSkeinAlgebra.mk o k A Kinf := by
  rw [add_comm]
  exact congrArg MulOpposite.op (mk_skeinTriple o k A h)

/-- The trivial loop relation: `[K ⊔ O] = -(A² + A⁻²) [K]` for every union of a tangle with a
trivial loop. -/
theorem mk_eq_of_isTrivialLoopUnion {K K' : StatedTangle I (I.boundary S) Unit}
    (h : StatedTangle.IsTrivialLoopUnion o K K') :
    BonahonWongSkeinAlgebra.mk o k A K' =
      -(((A : k) ^ 2 + ((A⁻¹ : kˣ) : k) ^ 2) • BonahonWongSkeinAlgebra.mk o k A K) := by
  rw [pow_two, pow_two]
  exact congrArg MulOpposite.op (mk_trivialLoop o k A h)

/-- The classes of tangles span the algebra as a module over the coefficients. -/
theorem span_range_mk_eq_top :
    Submodule.span k (Set.range (BonahonWongSkeinAlgebra.mk o k A)) = ⊤ := by
  have h := congrArg (Submodule.map (MulOpposite.opLinearEquiv k).toLinearMap)
    (span_range_mk (X := I.boundary S) (L := Unit) o k A)
  rw [Submodule.map_span, Submodule.map_top, LinearMap.range_eq_top.2
    (MulOpposite.opLinearEquiv k).surjective, ← Set.range_comp] at h
  exact h

/-- **Universal property.**  A function on tangles with values in a module which is invariant
under isotopy and satisfies the relation of Kauffman triples and the trivial loop relation
factors through the class map, by exactly one linear map: nothing else is divided out. -/
theorem existsUnique_linearMap {M : Type*} [AddCommGroup M] [Module k M]
    (f : StatedTangle I (I.boundary S) Unit → M)
    (hiso : ∀ K K' : StatedTangle I (I.boundary S) Unit, K.IsotopicB K' → f K = f K')
    (htriple : ∀ K₁ Kinf K₀ : StatedTangle I (I.boundary S) Unit,
      StatedTangle.IsSkeinTriple o K₁ Kinf K₀ →
        f K₁ = ((A⁻¹ : kˣ) : k) • f K₀ + (A : k) • f Kinf)
    (hloop : ∀ K K' : StatedTangle I (I.boundary S) Unit,
      StatedTangle.IsTrivialLoopUnion o K K' →
        f K' = -(((A : k) ^ 2 + ((A⁻¹ : kˣ) : k) ^ 2) • f K)) :
    ∃! F : BonahonWongSkeinAlgebra o k A →ₗ[k] M,
      ∀ K, F (BonahonWongSkeinAlgebra.mk o k A K) = f K := by
  obtain ⟨F₀, hF₀, huniq⟩ := existsUnique_lift (X := I.boundary S) (L := Unit) o k A f hiso
    (fun K₁ Kinf K₀ h => by rw [htriple K₁ Kinf K₀ h, add_comm])
    (fun K K' h => by rw [hloop K K' h, pow_two, pow_two])
  refine ⟨F₀ ∘ₗ (MulOpposite.opLinearEquiv k).symm.toLinearMap, fun K => hF₀ K, fun F' hF' => ?_⟩
  have h1 : F' ∘ₗ (MulOpposite.opLinearEquiv k).toLinearMap = F₀ := huniq _ fun K => hF' K
  rw [← h1]
  rfl

/-- The product is superposition with the first factor below: the class of `K₁` times the class
of `K₂` is the class of the tangle whose points are those of `K₁`, moved to the negative heights
by `t ↦ -exp (-t)`, and those of `K₂`, moved to the positive heights by `t ↦ exp t`. -/
theorem mk_mul_mk (K₁ K₂ K : StatedTangle I (I.boundary S) Unit)
    (hK : K.1.1 = Prod.map id Real.exp '' K₂.1.1 ∪
      Prod.map id (fun t : ℝ => -Real.exp (-t)) '' K₁.1.1)
    (hK' : ∀ l, K.1.2 l = Prod.map id Real.exp '' K₂.1.2 l ∪
      Prod.map id (fun t : ℝ => -Real.exp (-t)) '' K₁.1.2 l) :
    BonahonWongSkeinAlgebra.mk o k A K₁ * BonahonWongSkeinAlgebra.mk o k A K₂ =
      BonahonWongSkeinAlgebra.mk o k A K := by
  obtain rfl : K = K₂.stack K₁ := Subtype.ext (Prod.ext hK (funext hK'))
  exact congrArg MulOpposite.op (TangleSkein.mk_mul_mk o (I.boundary S) Unit k A K₂ K₁)

/-- The superposition of two tangles is a tangle: the tangle of the preceding test exists. -/
theorem exists_mk_mul_mk (K₁ K₂ : StatedTangle I (I.boundary S) Unit) :
    ∃ K : StatedTangle I (I.boundary S) Unit,
      K.1.1 = Prod.map id Real.exp '' K₂.1.1 ∪
        Prod.map id (fun t : ℝ => -Real.exp (-t)) '' K₁.1.1 ∧
      (∀ l, K.1.2 l = Prod.map id Real.exp '' K₂.1.2 l ∪
        Prod.map id (fun t : ℝ => -Real.exp (-t)) '' K₁.1.2 l) ∧
      BonahonWongSkeinAlgebra.mk o k A K₁ * BonahonWongSkeinAlgebra.mk o k A K₂ =
        BonahonWongSkeinAlgebra.mk o k A K :=
  ⟨K₂.stack K₁, rfl, fun _ => rfl, mk_mul_mk o k A K₁ K₂ _ rfl fun _ => rfl⟩

/-- **The product as the source defines it.**  If every point of the tangle `K₁` is lower than
every point of the tangle `K₂`, and `U` is the tangle made of the two, then the product of the
classes of `K₁` and `K₂` is the class of `U`: the first factor lies below the second, and the
two changes of height of the definition play no role. -/
theorem mk_mul_mk_of_below (K₁ K₂ U : StatedTangle I (I.boundary S) Unit)
    (h : ∀ p ∈ K₁.1.1, ∀ p' ∈ K₂.1.1, p.2 < p'.2) (hU : U.1.1 = K₁.1.1 ∪ K₂.1.1)
    (hU' : ∀ l, U.1.2 l = K₁.1.2 l ∪ K₂.1.2 l) :
    BonahonWongSkeinAlgebra.mk o k A K₁ * BonahonWongSkeinAlgebra.mk o k A K₂ =
      BonahonWongSkeinAlgebra.mk o k A U := by
  have hiso : (K₂.stack K₁).IsotopicB U := StatedTangle.stack_isotopic_union
    (fun p hp q hq _ => h q hq p hp) (fun p hp q hq _ _ _ => h q hq p hp)
    (Prod.ext (hU.trans (union_comm _ _)) (funext fun l => (hU' l).trans (union_comm _ _)))
  rw [mk_mul_mk o k A K₁ K₂ (K₂.stack K₁) rfl fun _ => rfl]
  exact mk_eq_mk_of_isotopic o k A hiso

/-- The unit of the algebra is the class of the tangle without points, and the structure map
sends a scalar to that multiple of it. -/
theorem one_eq_mk_and_algebraMap_eq (K₀ : StatedTangle I (I.boundary S) Unit)
    (hK₀ : K₀.1.1 = ∅) (r : k) :
    (1 : BonahonWongSkeinAlgebra o k A) = BonahonWongSkeinAlgebra.mk o k A K₀ ∧
      algebraMap k (BonahonWongSkeinAlgebra o k A) r =
        r • BonahonWongSkeinAlgebra.mk o k A K₀ := by
  obtain rfl := StatedTangle.eq_empty_of_fst_eq_empty hK₀
  exact ⟨rfl, congrArg MulOpposite.op (TangleSkein.algebraMap_apply o (I.boundary S) Unit k A r)⟩

/-- For a parameter with `A + A⁻¹ = 1` the algebra has a homomorphism of algebras to the ring of
coefficients which takes the value `1` on the class of every tangle. -/
theorem exists_algHom_mk_eq_one (hA : (A : k) + ((A⁻¹ : kˣ) : k) = 1) :
    ∃ ε : BonahonWongSkeinAlgebra o k A →ₐ[k] k,
      ∀ K : StatedTangle I (I.boundary S) Unit, ε (BonahonWongSkeinAlgebra.mk o k A K) = 1 := by
  obtain ⟨f, hf⟩ := exists_apply_mk_eq_one (X := I.boundary S) (L := Unit) o k A hA
  have hmul : ∀ x y : TangleSkein o (I.boundary S) Unit k A, f (x * y) = f x * f y := by
    intro x y
    refine TangleSkein.induction_on o (I.boundary S) Unit k A (p := fun x => f (x * y) = f x * f y)
      x (fun T₁ => ?_) (by rw [zero_mul, map_zero, zero_mul])
      (fun x₁ x₂ h₁ h₂ => by rw [add_mul, map_add, map_add, add_mul, h₁, h₂])
      (fun r x₁ h₁ => by rw [smul_mul_assoc, map_smul, map_smul, h₁, smul_mul_assoc])
    refine TangleSkein.induction_on o (I.boundary S) Unit k A
      (p := fun y => f (TangleSkein.mk o (I.boundary S) Unit k A T₁ * y) =
        f (TangleSkein.mk o (I.boundary S) Unit k A T₁) * f y)
      y (fun T₂ => ?_) (by rw [mul_zero, map_zero, mul_zero])
      (fun y₁ y₂ h₁ h₂ => by rw [mul_add, map_add, map_add, mul_add, h₁, h₂])
      (fun r y₁ h₁ => by rw [mul_smul_comm, map_smul, map_smul, h₁, mul_smul_comm])
    rw [TangleSkein.mk_mul_mk, hf, hf, hf, mul_one]
  refine ⟨AlgHom.ofLinearMap (f ∘ₗ (MulOpposite.opLinearEquiv k).symm.toLinearMap)
    (hf (StatedTangle.empty I (I.boundary S) Unit)) fun x y => ?_, fun K => hf K⟩
  exact (hmul (MulOpposite.unop y) (MulOpposite.unop x)).trans (mul_comm _ _)

/-- The algebra is not zero for such a parameter: over a ring of coefficients which is not zero,
with `A + A⁻¹ = 1`, no product of classes of tangles vanishes. -/
theorem mk_mul_mk_ne_zero [Nontrivial k] (hA : (A : k) + ((A⁻¹ : kˣ) : k) = 1)
    (K₁ K₂ : StatedTangle I (I.boundary S) Unit) :
    BonahonWongSkeinAlgebra.mk o k A K₁ * BonahonWongSkeinAlgebra.mk o k A K₂ ≠ 0 := by
  obtain ⟨ε, hε⟩ := exists_algHom_mk_eq_one o k A hA
  intro h
  have h1 := map_mul ε (BonahonWongSkeinAlgebra.mk o k A K₁) (BonahonWongSkeinAlgebra.mk o k A K₂)
  rw [h, map_zero, hε, hε, mul_one] at h1
  exact zero_ne_one h1

/-- **Tangles with ends are new elements.**  Over a ring of coefficients which is not zero, with
`A + A⁻¹ = 1`, the class of a tangle which has an end is not a scalar multiple of the unit. -/
theorem mk_ne_smul_one_of_ends [Nontrivial k] (hA : (A : k) + ((A⁻¹ : kˣ) : k) = 1)
    {K : StatedTangle I (I.boundary S) Unit} (hK : (K.1.2 ()).Nonempty) (c : k) :
    BonahonWongSkeinAlgebra.mk o k A K ≠ c • (1 : BonahonWongSkeinAlgebra o k A) := by
  obtain ⟨f, hf⟩ := exists_apply_mk_eq_one (X := I.boundary S) (L := Unit) o k A hA
  obtain ⟨g, hg1, hg0⟩ := exists_indicator_label (X := I.boundary S) o k A hA ()
  intro h
  have h' : TangleSkein.mk o (I.boundary S) Unit k A K =
      c • TangleSkein.mk o (I.boundary S) Unit k A (StatedTangle.empty I (I.boundary S) Unit) :=
    congrArg MulOpposite.unop h
  have e1 := congrArg f h'
  have e2 := congrArg g h'
  rw [map_smul, hf, hf, smul_eq_mul, mul_one] at e1
  rw [map_smul, hg1 K hK, hg0 _ rfl, smul_zero] at e2
  exact one_ne_zero e2

end General

/-! ### The weights of the two smoothings -/

section Chirality

/-- The framed tangles of the thickened plane, without states. -/
abbrev PlaneTangle : Type :=
  StatedTangle (𝓡 2) ((𝓡 2).boundary (EuclideanSpace ℝ (Fin 2))) Unit

/-- **The weight `A` belongs to the smoothing `K∞`.**  In the thickened plane, at a unit `A` with
`A⁴ - A² + 1 = 0` and `A⁶ ≠ 1`, a primitive twelfth root of unity, the relation with the two
coefficients exchanged fails for every Kauffman triple: `[K₁] ≠ A [K₀] + A⁻¹ [K∞]`. -/
theorem mk_ne_exchanged_of_kauffmanTriple {k : Type} [CommRing k] (A : kˣ)
    (hA : (A : k) ^ 4 - (A : k) ^ 2 + 1 = 0) (h6 : (A : k) ^ 6 ≠ 1)
    {K₁ Kinf K₀ : PlaneTangle}
    (h : StatedTangle.IsSkeinTriple (Manifold.Orientation.euclidean 2) K₁ Kinf K₀) :
    BonahonWongSkeinAlgebra.mk (Manifold.Orientation.euclidean 2) k A K₁ ≠
      (A : k) • BonahonWongSkeinAlgebra.mk (Manifold.Orientation.euclidean 2) k A K₀ +
        ((A⁻¹ : kˣ) : k) •
          BonahonWongSkeinAlgebra.mk (Manifold.Orientation.euclidean 2) k A Kinf := by
  intro h0
  refine mk_ne_swapped_of_isSkeinTriple _ Unit k A hA h6 h ?_
  rw [add_comm]
  exact congrArg MulOpposite.unop h0

end Chirality

/-! ### The order of the factors -/

section Order

/-- The framed tangles of the thickened ideal triangle, the strip `[0, 1] × ℝ` without the
point `(1, 1/2)` of its right edge, with ends over the boundary and without states. -/
abbrev TriangleTangle : Type :=
  StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
    (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary BigonTriangle.surface) Unit

/-- **The first factor lies below, and the order of the factors matters.**  The ideal triangle
is the strip `[0, 1] × ℝ` without the point `(1, 1/2)` of its right edge.  Let `K₀` and `K₁` be
the vertical ribbons at the height `0` over the segments `y = 0` and `y = 1`: both begin on the
left edge, `K₀` ends on the lower and `K₁` on the upper right edge.  Let `U` be the tangle made
of `K₀` and of `K₁` raised to the height `1`.  Over the integers modulo `3` at `A = -1`,
`[K₀] [K₁] = [U]` and `[K₁] [K₀] ≠ [U]`: in `[K₁] [K₀]` the ribbon over `y = 0` is the upper one,
and neither an isotopy nor the two relations change which of the two ends over the left edge,
the upper or the lower one, is joined to the lower right edge.  So the algebra is not
commutative. -/
theorem exists_mk_mul_mk_ne_idealTriangle :
    ∃ K₀ K₁ U : TriangleTangle,
      BonahonWongSkeinAlgebra.mk BigonTriangle.orientation (ZMod 3) (-1) K₀ *
          BonahonWongSkeinAlgebra.mk BigonTriangle.orientation (ZMod 3) (-1) K₁ =
        BonahonWongSkeinAlgebra.mk BigonTriangle.orientation (ZMod 3) (-1) U ∧
      BonahonWongSkeinAlgebra.mk BigonTriangle.orientation (ZMod 3) (-1) K₁ *
          BonahonWongSkeinAlgebra.mk BigonTriangle.orientation (ZMod 3) (-1) K₀ ≠
        BonahonWongSkeinAlgebra.mk BigonTriangle.orientation (ZMod 3) (-1) U ∧
      (∀ q : BigonTriangle.surface × ℝ, q ∈ K₀.1.1 ↔
        (q.1 : Icc (0 : ℝ) 1 × ℝ).2 = 0 ∧ |q.2| ≤ 1 / 4) ∧
      (∀ q : BigonTriangle.surface × ℝ, q ∈ K₁.1.1 ↔
        (q.1 : Icc (0 : ℝ) 1 × ℝ).2 = 1 ∧ |q.2| ≤ 1 / 4) ∧
      (∀ q : BigonTriangle.surface × ℝ, q ∈ U.1.1 ↔
        (q.1 : Icc (0 : ℝ) 1 × ℝ).2 = 0 ∧ |q.2| ≤ 1 / 4 ∨
          (q.1 : Icc (0 : ℝ) 1 × ℝ).2 = 1 ∧ |q.2 - 1| ≤ 1 / 4) := by
  have : Fact (1 < 3) := ⟨by norm_num⟩
  set σ : Fin 2 → Bool → Unit := fun _ _ => () with hσ
  have hflat : ((BigonTriangle.arcTangle 1 (σ 1)).stack
      (BigonTriangle.arcTangle 0 (σ 0))).IsotopicB
        (BigonTriangle.pairTangle ![0, 1] Bigon.separated_flat₂ ![0, 1] σ) :=
    BigonTriangle.isotopic_stack_arcTangle σ Bigon.separated_flat₂ (k₁ := 1) (k₂ := 0)
      (by decide) rfl rfl
  refine ⟨BigonTriangle.arcTangle 0 (σ 0), BigonTriangle.arcTangle 1 (σ 1),
    BigonTriangle.pairTangle ![0, 1] Bigon.separated_flat₂ ![0, 1] σ, ?_, fun h => ?_,
    fun q => ?_, fun q => ?_, fun q => ?_⟩
  · rw [mk_mul_mk BigonTriangle.orientation (ZMod 3) (-1) _ _
      ((BigonTriangle.arcTangle 1 (σ 1)).stack (BigonTriangle.arcTangle 0 (σ 0))) rfl
      fun _ => rfl]
    exact mk_eq_mk_of_isotopic _ _ _ hflat
  · rw [mk_mul_mk BigonTriangle.orientation (ZMod 3) (-1) _ _
      ((BigonTriangle.arcTangle 0 (σ 0)).stack (BigonTriangle.arcTangle 1 (σ 1))) rfl
      fun _ => rfl, ← mk_eq_mk_of_isotopic BigonTriangle.orientation (ZMod 3) (-1) hflat] at h
    exact BigonTriangle.mk_stack_arcTangle_ne (σ 0) (σ 1) (by decide) (by decide)
      (congrArg MulOpposite.unop h)
  · rw [BigonTriangle.mem_arcTangle_bands]
    simp
  · rw [BigonTriangle.mem_arcTangle_bands]
    simp
  · rw [BigonTriangle.mem_pairTangle_bands]
    simp [Fin.exists_fin_two]

end Order

/-! ### Examples over the complex numbers -/

section Complex

/-- The complex number `1/2 + (√3/2) i`, a primitive sixth root of unity, with its inverse
`1/2 - (√3/2) i`. -/
def sixthRoot : ℂˣ where
  val := ⟨1 / 2, √3 / 2⟩
  inv := ⟨1 / 2, -(√3 / 2)⟩
  val_inv := by
    apply Complex.ext <;> simp
    · nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
    · ring
  inv_val := by
    apply Complex.ext <;> simp
    · nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
    · ring

/-- The sixth root of unity `A = 1/2 + (√3/2) i` satisfies `A + A⁻¹ = 1`. -/
theorem sixthRoot_add_inv : (sixthRoot : ℂ) + ((sixthRoot⁻¹ : ℂˣ) : ℂ) = 1 := by
  apply Complex.ext <;> simp [sixthRoot]
  norm_num

/-- The complex number `√3/2 + (1/2) i`, a primitive twelfth root of unity, with its inverse
`√3/2 - (1/2) i`. -/
def twelfthRoot : ℂˣ where
  val := ⟨√3 / 2, 1 / 2⟩
  inv := ⟨√3 / 2, -(1 / 2)⟩
  val_inv := by
    apply Complex.ext <;> simp
    · nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
    · ring
  inv_val := by
    apply Complex.ext <;> simp
    · nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
    · ring

/-- The twelfth root of unity `A = √3/2 + (1/2) i` satisfies `A⁴ - A² + 1 = 0` and `A⁶ ≠ 1`:
its square is `1/2 + (√3/2) i` and its sixth power is `-1`. -/
theorem twelfthRoot_primitive :
    (twelfthRoot : ℂ) ^ 4 - (twelfthRoot : ℂ) ^ 2 + 1 = 0 ∧ (twelfthRoot : ℂ) ^ 6 ≠ 1 := by
  have h3 : √3 * √3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have h2 : (twelfthRoot : ℂ) ^ 2 = ⟨1 / 2, √3 / 2⟩ := by
    rw [pow_two]
    apply Complex.ext <;> simp [twelfthRoot]
    · nlinarith
    · ring
  have h4 : (twelfthRoot : ℂ) ^ 4 = ⟨-(1 / 2), √3 / 2⟩ := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, h2, pow_two]
    apply Complex.ext <;> simp
    · nlinarith
    · ring
  have h6 : (twelfthRoot : ℂ) ^ 6 = -1 := by
    rw [show (6 : ℕ) = 4 + 2 from rfl, pow_add, h4, h2]
    apply Complex.ext <;> simp
    · nlinarith
    · ring
  refine ⟨?_, ?_⟩
  · rw [h4, h2]
    apply Complex.ext <;> simp
    norm_num
  · rw [h6]
    norm_num

/-- **The trivial loop of the half-plane is the scalar `-(A² + A⁻²)`.**  The closed half-plane
is a closed disc without one boundary point.  The flat annulus at height `0` between two closed
curves around its interior point `(1, 0)` is a tangle without ends, and over every ring of
coefficients its class is `-(A² + A⁻²)` times the unit: the element `O + (A² + A⁻²) ∅` of the
source vanishes in the algebra. -/
theorem exists_mk_trivialLoop_halfPlane :
    ∃ O : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) Unit,
      O.1.1 = {q | q.2 = 0 ∧ ∃ u : ℝ, q.1.1 0 = Real.exp u ∧
        1 ≤ u * u + q.1.1 1 * q.1.1 1 ∧ u * u + q.1.1 1 * q.1.1 1 ≤ 4} ∧
      O.1.2 () = ∅ ∧
      ∀ (k : Type) [CommRing k] (A : kˣ),
        BonahonWongSkeinAlgebra.mk HalfPlaneBand.halfPlaneOrientation k A O =
          -(((A : k) ^ 2 + ((A⁻¹ : kˣ) : k) ^ 2) •
            (1 : BonahonWongSkeinAlgebra HalfPlaneBand.halfPlaneOrientation k A)) :=
  ⟨unknot _ Unit, unknot_bands _ Unit, unknot_ends _ Unit (), fun k _ A =>
    mk_eq_of_isTrivialLoopUnion HalfPlaneBand.halfPlaneOrientation k A
      (isTrivialLoopUnion_unknot _ Unit)⟩

/-- **An arc of the half-plane.**  The vertical ribbon of half-width `1/2` over the arc
`t ↦ (t (1 - t), t)` of the half-plane, rising from the height `0` at the boundary point `(0, 0)`
to the height `2` at the boundary point `(0, 1)`, is a tangle with two ends.  At
`A = 1/2 + (√3/2) i` its class in the algebra over the complex numbers is not a scalar multiple
of the unit, and the square of its class is not zero. -/
theorem exists_mk_arc_halfPlane :
    ∃ K : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) Unit,
      K.1.1 = {p | ∃ t ∈ Icc (0 : ℝ) 1,
        p.1.val 0 = t * (1 - t) ∧ p.1.val 1 = t ∧ |p.2 - 2 * t| ≤ 1 / 2} ∧
      K.1.2 () = {p | p.1.val 0 = 0 ∧
        ((p.1.val 1 = 0 ∧ |p.2| ≤ 1 / 2) ∨ (p.1.val 1 = 1 ∧ |p.2 - 2| ≤ 1 / 2))} ∧
      (∀ c : ℂ, BonahonWongSkeinAlgebra.mk HalfPlaneBand.halfPlaneOrientation ℂ sixthRoot K ≠
        c • (1 : BonahonWongSkeinAlgebra HalfPlaneBand.halfPlaneOrientation ℂ sixthRoot)) ∧
      BonahonWongSkeinAlgebra.mk HalfPlaneBand.halfPlaneOrientation ℂ sixthRoot K *
        BonahonWongSkeinAlgebra.mk HalfPlaneBand.halfPlaneOrientation ℂ sixthRoot K ≠ 0 := by
  obtain ⟨K, hK, hKe⟩ := exists_uTurn Unit () ()
  have he : K.1.2 () = {p | p.1.val 0 = 0 ∧
      ((p.1.val 1 = 0 ∧ |p.2| ≤ 1 / 2) ∨ (p.1.val 1 = 1 ∧ |p.2 - 2| ≤ 1 / 2))} := by
    rw [hKe]
    ext p
    simp
  have hne : (K.1.2 ()).Nonempty := by
    rw [hKe]
    exact ⟨(arch id 0, 0), by simp [arch_val_zero],
      Or.inl ⟨rfl, by simp [arch_val_one], by norm_num⟩⟩
  exact ⟨K, hK, he, fun c => mk_ne_smul_one_of_ends _ ℂ sixthRoot sixthRoot_add_inv hne c,
    mk_mul_mk_ne_zero _ ℂ sixthRoot sixthRoot_add_inv K K⟩

/-- **A Kauffman triple of the plane over the complex numbers.**  The thickened plane has a
Kauffman triple, and at `A = √3/2 + (1/2) i` every Kauffman triple `(K₁, K₀, K∞)` of the plane
satisfies `[K₁] = A⁻¹ [K₀] + A [K∞]` and does not satisfy `[K₁] = A [K₀] + A⁻¹ [K∞]`. -/
theorem exists_kauffmanTriple_plane :
    (∀ K₁ Kinf K₀ : PlaneTangle,
      StatedTangle.IsSkeinTriple (Manifold.Orientation.euclidean 2) K₁ Kinf K₀ →
        BonahonWongSkeinAlgebra.mk (Manifold.Orientation.euclidean 2) ℂ twelfthRoot K₁ =
            ((twelfthRoot⁻¹ : ℂˣ) : ℂ) •
                BonahonWongSkeinAlgebra.mk (Manifold.Orientation.euclidean 2) ℂ twelfthRoot K₀ +
              (twelfthRoot : ℂ) •
                BonahonWongSkeinAlgebra.mk (Manifold.Orientation.euclidean 2) ℂ twelfthRoot Kinf ∧
          BonahonWongSkeinAlgebra.mk (Manifold.Orientation.euclidean 2) ℂ twelfthRoot K₁ ≠
            (twelfthRoot : ℂ) •
                BonahonWongSkeinAlgebra.mk (Manifold.Orientation.euclidean 2) ℂ twelfthRoot K₀ +
              ((twelfthRoot⁻¹ : ℂˣ) : ℂ) •
                BonahonWongSkeinAlgebra.mk (Manifold.Orientation.euclidean 2) ℂ twelfthRoot
                  Kinf) ∧
    ∃ K₁ Kinf K₀ : PlaneTangle,
      StatedTangle.IsSkeinTriple (Manifold.Orientation.euclidean 2) K₁ Kinf K₀ :=
  ⟨fun _ _ _ h =>
    ⟨mk_eq_of_kauffmanTriple (Manifold.Orientation.euclidean 2) ℂ twelfthRoot h,
      mk_ne_exchanged_of_kauffmanTriple twelfthRoot twelfthRoot_primitive.1
        twelfthRoot_primitive.2 h⟩, ⟨_, _, _, RibbonCurl.curl_triple _ Unit⟩⟩

end Complex

/-! ### The framing relation -/

section Twist

/-- **One full turn of the framing is the factor `-A³`.**  In the thickened plane take the
ribbon of half-width `w` along the circle of radius `2` at the height `0` whose cross-section at
the angle `θ` is the segment of the points at the distance `2 - a cos θ` from the axis and at the
height `a sin θ`, for `|a| ≤ w`: once around the circle it makes one full right-handed turn about
it.  For every small enough `w` it is a tangle without ends, and over every ring of coefficients
its class is `-A³` times the class of the flat annulus between the circles of radii `1` and `2`.
Were the weight `A` given to the other smoothing, the factor would be `-A⁻³`. -/
theorem exists_mk_twistedRibbon :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : ℝ, 0 < w → w ≤ ε →
      ∃ K O : PlaneTangle,
        K.1.1 = {p | ∃ θ a : ℝ, |a| ≤ w ∧
          p = (!₂[(2 - a * Real.cos θ) * Real.cos θ, (2 - a * Real.cos θ) * Real.sin θ],
            a * Real.sin θ)} ∧
        O.1.1 = {p | p.2 = 0 ∧ 1 ≤ p.1 0 * p.1 0 + p.1 1 * p.1 1 ∧
          p.1 0 * p.1 0 + p.1 1 * p.1 1 ≤ 4} ∧
        K.1.2 () = ∅ ∧ O.1.2 () = ∅ ∧
        ∀ (k : Type) [CommRing k] (A : kˣ),
          BonahonWongSkeinAlgebra.mk (Manifold.Orientation.euclidean 2) k A K =
            -((A : k) ^ 3 •
              BonahonWongSkeinAlgebra.mk (Manifold.Orientation.euclidean 2) k A O) := by
  obtain ⟨ε, hε, H⟩ := RibbonCurl.exists_twist_relation
    ((𝓡 2).boundary (EuclideanSpace ℝ (Fin 2))) Unit
  refine ⟨ε, hε, fun w hw hwε => ?_⟩
  obtain ⟨K, O, hK, hO, hKe, hOe, hrel⟩ := H w hw hwε
  refine ⟨K, O, hK.trans (image_split_twistRibbon w), hO.trans image_split_standardAnnulus,
    congrFun hKe (), congrFun hOe (), fun k _ A => ?_⟩
  exact hrel A
    (fun c => (MulOpposite.op (Submodule.Quotient.mk (Finsupp.single c 1)) :
      BonahonWongSkeinAlgebra (Manifold.Orientation.euclidean 2) k A))
    (fun Tp TA TB h => congrArg MulOpposite.op
      (mk_skeinTriple (Manifold.Orientation.euclidean 2) k A h))
    (fun T T' h => congrArg MulOpposite.op
      (mk_trivialLoop (Manifold.Orientation.euclidean 2) k A h))

end Twist

end

end Skein.BonahonWongSkeinAlgebraSanity
