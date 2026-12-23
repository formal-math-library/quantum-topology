/-
Tests for the skein algebra of a marked surface as an algebra.
-/
import Canon.Skein.Muller.SkeinAlgebra
import Canon.Skein.MullerAlgebra.Sanity
import Canon.Lemmas.Skein.MullerBaseChangeMap
import Canon.Lemmas.Skein.F9
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Tests for `Skein.mullerSkeinAlgebra`

* The algebra: its elements are those of the skein module; its product is the superposition
  product `Skein.MullerSkein.mul`; the product of the classes of two links is the class of the
  first placed over the second, the two being given by their points, and in the form of the
  source: when every point of the first is higher than every point of the second, the product
  is the class of their union.  The class of the empty link is a unit on both sides, and the
  structure map sends a scalar to the corresponding multiple of it.  The ring and the algebra
  structure are those which the skein module carries as instances.  The classes of links span
  the algebra, and its product is the only bilinear one which sends two classes to the class of
  the first placed over the second.
* The algebra is a quotient of the skein algebra of tangles with ends over the marked points,
  and it is the skein algebra of framed links when there are no marked points.
* Real examples, in the closed half-plane.  With the two marked boundary points `(0, 0)` and
  `(0, 1)`: the square of the class of the U-turn is the class of two parallel U-turns, and the
  product of the U-turn with a trivial arc is zero.  With the three marked boundary points
  `(0, -10)`, `(0, -8)`, `(0, 9)` and two arcs ending at `(0, 9)`: the product of the two arcs
  is the class of their union in which the first factor ends over the second, and it is `q`
  times the product in the other order.
* Things that fail: over the integers modulo `3` at `q = -1` the algebra of the half-plane with
  two marked points is not the zero algebra; the algebra of the half-plane with three marked
  points is not commutative, and the product of the two arcs in the other order is not the class
  of the union in which the first ends over the second.
* The ground ring of the source: over the Laurent polynomials with integer coefficients in an
  indeterminate `T = q^(1/2)`, at `q = T²`, the two arcs commute up to the factor `T²`, and they
  do not commute: there the algebra of the half-plane with three marked points is not
  commutative and not zero.
* Change of coefficients: a homomorphism of commutative rings which sends `q` to `q'` induces a
  homomorphism of rings between the skein algebras which sends the class of a link to the class
  of the same link; so every skein algebra at a square `q = a²` receives the algebra of the
  source.
-/

namespace Skein.MullerSkeinAlgebraSanity

open scoped Manifold ContDiff
open Set

/-! ### The algebra -/

section Properties

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (P : Set S) (R : Type*) [CommRing R] (q : Rˣ)

/-- The elements of the skein algebra of a marked surface are those of its skein module. -/
theorem mullerSkeinAlgebra_carrier :
    (mullerSkeinAlgebra o P R q : Type _) = MullerSkein o P R q :=
  rfl

/-- The product of the skein algebra is the superposition product of the skein module. -/
theorem mullerSkeinAlgebra_mul (x y : mullerSkeinAlgebra o P R q) :
    x * y = MullerSkein.mul o P R q x y :=
  rfl

/-- The ring structure of the skein algebra is the one which the skein module carries as an
instance. -/
theorem mullerSkeinAlgebra_isRing :
    (mullerSkeinAlgebra o P R q).isRing = (inferInstance : Ring (MullerSkein o P R q)) :=
  rfl

/-- The algebra structure of the skein algebra over the ground ring is the one which the skein
module carries as an instance. -/
theorem mullerSkeinAlgebra_isAlgebra :
    (mullerSkeinAlgebra o P R q).isAlgebra = (inferInstance : Algebra R (MullerSkein o P R q)) :=
  rfl

/-- In the skein algebra the product of the classes of two links is the class of the first
placed over the second: the link whose points are those of the first, moved to the positive
heights by `t ↦ exp t`, and those of the second, moved to the negative heights by
`t ↦ -exp (-t)`. -/
theorem mullerSkeinAlgebra_mul_eq_mk {x y : mullerSkeinAlgebra o P R q}
    (T₁ T₂ T : StatedTangle I P Unit) (hx : x = MullerSkein.mk o P R q T₁)
    (hy : y = MullerSkein.mk o P R q T₂)
    (hT : T.1.1 = Prod.map id Real.exp '' T₁.1.1 ∪
      Prod.map id (fun t : ℝ => -Real.exp (-t)) '' T₂.1.1) :
    x * y = MullerSkein.mk o P R q T := by
  rw [hx, hy]
  exact MullerAlgebraSanity.mul_mk_mk o P R q T₁ T₂ T hT

/-- **The product as the source defines it.**  If every point of the link `T₁` is higher than
every point of the link `T₂`, and `T` is the link made of the two, then the product of the
classes of `T₁` and `T₂` in the skein algebra is the class of `T`: the superposition of the
first over the second. -/
theorem mullerSkeinAlgebra_mul_eq_mk_of_lt {x y : mullerSkeinAlgebra o P R q}
    (T₁ T₂ T : StatedTangle I P Unit) (hx : x = MullerSkein.mk o P R q T₁)
    (hy : y = MullerSkein.mk o P R q T₂)
    (h : ∀ p ∈ T₁.1.1, ∀ p' ∈ T₂.1.1, p'.2 < p.2) (hT : T.1.1 = T₁.1.1 ∪ T₂.1.1)
    (hT' : ∀ l, T.1.2 l = T₁.1.2 l ∪ T₂.1.2 l) :
    x * y = MullerSkein.mk o P R q T := by
  rw [hx, hy]
  exact MullerAlgebraSanity.mul_mk_mk_of_lt o P R q T₁ T₂ T h hT hT'

/-- The unit of the skein algebra is the class of the empty link. -/
theorem mullerSkeinAlgebra_one (T₀ : StatedTangle I P Unit) (hT₀ : T₀.1.1 = ∅) :
    (1 : mullerSkeinAlgebra o P R q) = MullerSkein.mk o P R q T₀ := by
  obtain rfl : T₀ = StatedTangle.empty I P Unit := StatedTangle.ext_of_fst_eq hT₀
  rfl

/-- The class of the empty link is a unit of the skein algebra on both sides. -/
theorem mullerSkeinAlgebra_mk_empty_mul {e : mullerSkeinAlgebra o P R q}
    (T₀ : StatedTangle I P Unit) (hT₀ : T₀.1.1 = ∅) (he : e = MullerSkein.mk o P R q T₀)
    (x : mullerSkeinAlgebra o P R q) : e * x = x ∧ x * e = x := by
  rw [he, ← mullerSkeinAlgebra_one o P R q T₀ hT₀]
  exact ⟨one_mul x, mul_one x⟩

/-- The scalars of the skein algebra are the multiples of the class of the empty link, for the
scalar multiplication of the skein module. -/
theorem mullerSkeinAlgebra_algebraMap (T₀ : StatedTangle I P Unit) (hT₀ : T₀.1.1 = ∅) (c : R) :
    algebraMap R (mullerSkeinAlgebra o P R q) c = c • MullerSkein.mk o P R q T₀ :=
  (MullerAlgebraSanity.algebraMap_mul o P R q T₀ hT₀ c 0).1

/-- Every element of the skein algebra is a linear combination of classes of links. -/
theorem mullerSkeinAlgebra_mem_span (x : mullerSkeinAlgebra o P R q) :
    x ∈ Submodule.span R (Set.range (MullerSkein.mk o P R q)) := by
  rw [MullerSkein.span_range_mk]
  trivial

/-- A bilinear map on the skein module which sends the classes of two links to the class of the
first stacked above the second is the superposition product. -/
theorem mul_eq_of_forall_mk
    (m : MullerSkein o P R q →ₗ[R] MullerSkein o P R q →ₗ[R] MullerSkein o P R q)
    (hm : ∀ T₁ T₂ : StatedTangle I P Unit,
      m (MullerSkein.mk o P R q T₁) (MullerSkein.mk o P R q T₂) =
        MullerSkein.mk o P R q (T₁.stack T₂))
    (x y : MullerSkein o P R q) : m x y = MullerSkein.mul o P R q x y := by
  refine MullerSkein.induction_on o P R q x
    (p := fun x => ∀ y, m x y = MullerSkein.mul o P R q x y)
    (fun T₁ y => ?_) (fun y => by rw [map_zero, map_zero])
    (fun x x' hx hx' y => by rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
      hx, hx'])
    (fun c x hx y => by rw [map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, hx])
    y
  refine MullerSkein.induction_on o P R q y
    (p := fun y => m (MullerSkein.mk o P R q T₁) y =
      MullerSkein.mul o P R q (MullerSkein.mk o P R q T₁) y)
    (fun T₂ => ?_) (by rw [map_zero, map_zero])
    (fun y y' hy hy' => by rw [map_add, map_add, hy, hy'])
    (fun c y hy => by rw [map_smul, map_smul, hy])
  rw [hm T₁ T₂, MullerSkein.mul_apply, MullerSkein.mk_mul_mk]

/-- **The product of the skein algebra is the only bilinear product given by superposition.**
A bilinear map on the skein algebra which sends the classes of two links to the class of the
first placed over the second is the product of the algebra. -/
theorem mullerSkeinAlgebra_mul_unique
    (m : mullerSkeinAlgebra o P R q →ₗ[R] mullerSkeinAlgebra o P R q →ₗ[R]
      mullerSkeinAlgebra o P R q)
    (hm : ∀ T₁ T₂ T : StatedTangle I P Unit,
      T.1.1 = Prod.map id Real.exp '' T₁.1.1 ∪
        Prod.map id (fun t : ℝ => -Real.exp (-t)) '' T₂.1.1 →
      m (MullerSkein.mk o P R q T₁) (MullerSkein.mk o P R q T₂) = MullerSkein.mk o P R q T)
    (x y : mullerSkeinAlgebra o P R q) : m x y = x * y :=
  mul_eq_of_forall_mk o P R q m (fun T₁ T₂ => hm T₁ T₂ (T₁.stack T₂) rfl) x y

/-- The skein algebra of the marked surface is a quotient of the skein algebra of tangles with
ends over the marked points: the map which sends the class of a tangle there to its class in
the skein algebra of the marked surface is a surjective map of algebras. -/
theorem mullerSkeinAlgebra_exists_algHom_tangleSkein :
    ∃ π : TangleSkein o P Unit R q →ₐ[R] mullerSkeinAlgebra o P R q, Function.Surjective π ∧
      ∀ T, π (TangleSkein.mk o P Unit R q T) = MullerSkein.mk o P R q T := by
  obtain ⟨π, hπ, hmk, -⟩ := MullerAlgebraSanity.exists_algHom_tangleSkein o P R q
  exact ⟨π, hπ, hmk⟩

/-- **No marked points.**  The skein algebra of a marked surface without marked points is the
skein algebra of framed links in the thickened surface: the map which sends the class of a link
there to its class is an isomorphism of algebras. -/
theorem mullerSkeinAlgebra_exists_algEquiv_tangleSkein :
    ∃ e : TangleSkein o (∅ : Set S) Unit R q ≃ₐ[R] mullerSkeinAlgebra o (∅ : Set S) R q,
      ∀ T, e (TangleSkein.mk o ∅ Unit R q T) = MullerSkein.mk o ∅ R q T := by
  obtain ⟨e, hmk, -⟩ := MullerAlgebraSanity.exists_algEquiv_tangleSkein o R q
  exact ⟨e, hmk⟩

end Properties

/-! ### Change of coefficients -/

section BaseChange

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (P : Set S) {R : Type*} [CommRing R] {R' : Type*} [CommRing R']
  {q : Rˣ} {q' : R'ˣ}

/-- The change of coefficients of the skein module along a ring homomorphism `f` with
`f q = q'` sends the superposition product at `q` to the superposition product at `q'`. -/
theorem baseChange_mul (f : R →+* R') (hq : f (q : R) = (q' : R')) (x y : MullerSkein o P R q) :
    MullerSkein.baseChange o P f hq (MullerSkein.mul o P R q x y) =
      MullerSkein.mul o P R' q' (MullerSkein.baseChange o P f hq x)
        (MullerSkein.baseChange o P f hq y) := by
  refine MullerSkein.induction_on o P R q x
    (p := fun x => ∀ y, MullerSkein.baseChange o P f hq (MullerSkein.mul o P R q x y) =
      MullerSkein.mul o P R' q' (MullerSkein.baseChange o P f hq x)
        (MullerSkein.baseChange o P f hq y))
    (fun T₁ y => ?_) (fun y => by simp only [map_zero, LinearMap.zero_apply])
    (fun x x' hx hx' y => by simp only [map_add, LinearMap.add_apply, hx, hx'])
    (fun c x hx y => by simp only [map_smul, map_smulₛₗ, LinearMap.smul_apply, hx]) y
  refine MullerSkein.induction_on o P R q y
    (p := fun y => MullerSkein.baseChange o P f hq
        (MullerSkein.mul o P R q (MullerSkein.mk o P R q T₁) y) =
      MullerSkein.mul o P R' q' (MullerSkein.baseChange o P f hq (MullerSkein.mk o P R q T₁))
        (MullerSkein.baseChange o P f hq y))
    (fun T₂ => ?_) (by simp only [map_zero])
    (fun y y' hy hy' => by simp only [map_add, hy, hy'])
    (fun c y hy => by simp only [map_smul, map_smulₛₗ, hy])
  rw [MullerSkein.mul_apply, MullerSkein.mk_mul_mk, MullerSkein.baseChange_mk,
    MullerSkein.baseChange_mk, MullerSkein.baseChange_mk, MullerSkein.mul_apply,
    MullerSkein.mk_mul_mk]

/-- **Change of coefficients.**  A homomorphism of commutative rings `f : R → R'` which sends
the unit `q` to the unit `q'` induces a homomorphism of rings from the skein algebra over `R` at
`q` to the skein algebra over `R'` at `q'`: it sends the class of every link to the class of the
same link, and a scalar multiple `c • x` to `f c` times the image of `x`. -/
theorem mullerSkeinAlgebra_exists_ringHom_baseChange (f : R →+* R')
    (hq : f (q : R) = (q' : R')) :
    ∃ φ : mullerSkeinAlgebra o P R q →+* mullerSkeinAlgebra o P R' q',
      (∀ T : StatedTangle I P Unit,
        φ (MullerSkein.mk o P R q T) = MullerSkein.mk o P R' q' T) ∧
      ∀ (c : R) (x : mullerSkeinAlgebra o P R q), φ (c • x) = f c • φ x := by
  let φ₀ : MullerSkein o P R q →+* MullerSkein o P R' q' :=
    { toFun := MullerSkein.baseChange o P f hq
      map_one' := MullerSkein.baseChange_mk o P f hq (StatedTangle.empty I P Unit)
      map_mul' := baseChange_mul o P f hq
      map_zero' := map_zero _
      map_add' := map_add _ }
  exact ⟨φ₀, fun T => MullerSkein.baseChange_mk o P f hq T,
    fun c x => map_smulₛₗ (MullerSkein.baseChange o P f hq) c x⟩

/-- **Every skein algebra at a square receives the algebra of the source.**  For a unit `a` of a
commutative ring `R`, the evaluation `T ↦ a` of Laurent polynomials with integer coefficients
induces a homomorphism of rings from the skein algebra over the ground ring of the source, at
`q = T²`, to the skein algebra over `R` at `q = a²`, which sends the class of every link to the
class of the same link. -/
theorem mullerSkeinAlgebra_exists_ringHom_laurent (R : Type*) [CommRing R] (a : Rˣ) :
    ∃ φ : mullerSkeinAlgebra o P (LaurentPolynomial ℤ)
          ((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit ^ 2) →+*
        mullerSkeinAlgebra o P R (a ^ 2),
      ∀ T : StatedTangle I P Unit,
        φ (MullerSkein.mk o P (LaurentPolynomial ℤ)
          ((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit ^ 2) T) =
            MullerSkein.mk o P R (a ^ 2) T := by
  have hq : LaurentPolynomial.eval₂ (Int.castRingHom R) a
      ((((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit ^ 2 : (LaurentPolynomial ℤ)ˣ)) :
        LaurentPolynomial ℤ) = ((a ^ 2 : Rˣ) : R) := by
    rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, map_pow, LaurentPolynomial.eval₂_T, zpow_one,
      Units.val_pow_eq_pow_val]
  obtain ⟨φ, hφ, -⟩ := mullerSkeinAlgebra_exists_ringHom_baseChange o P
    (LaurentPolynomial.eval₂ (Int.castRingHom R) a) hq
  exact ⟨φ, hφ⟩

end BaseChange

/-! ### Examples in the half-plane with two marked points -/

section Examples

/-- The two marked points `(0, 0)` and `(0, 1)` on the boundary line of the closed half-plane
`{x | 0 ≤ x 0}`. -/
def marks : Set (EuclideanHalfSpace 2) :=
  {x | x.val 0 = 0 ∧ (x.val 1 = 0 ∨ x.val 1 = 1)}

/-- The band of half-width `r` standing vertically over the curve `t ↦ (t (1 - t), g t)`,
`0 ≤ t ≤ 1`, of the half-plane, at the heights `η t`: the curve leaves the boundary point
`(0, g 0)` at the height `η 0` and reaches the boundary point `(0, g 1)` at the height `η 1`. -/
def archBand (g η : ℝ → ℝ) (r : ℝ) : Set (EuclideanHalfSpace 2 × ℝ) :=
  {p | ∃ t ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc (-1 : ℝ) 1,
    p.1.val 0 = t * (1 - t) ∧ p.1.val 1 = g t ∧ p.2 = η t + r * s}

/-- In the skein algebra of the half-plane with the two marked boundary points `(0, 0)` and
`(0, 1)`, the square of the class of the U-turn, the arc over the curve `t ↦ (t (1 - t), t)`
from `(0, 0)` at height `0` to `(0, 1)` at height `2`, is the class of two parallel U-turns: one
at the heights `exp h` and one at the heights `-exp (-h)`, where `h` runs through the heights of
the U-turn. -/
theorem mullerSkeinAlgebra_mk_uTurn_mul_mk_uTurn (R : Type*) [CommRing R] (q : Rˣ) :
    ∃ U T : StatedTangle (𝓡∂ 2) marks Unit,
      U.1.1 = archBand (fun t => t) (fun t => 0 + (2 - 0) * t) (1 / 2) ∧
      T.1.1 = Prod.map id Real.exp '' archBand (fun t => t) (fun t => 0 + (2 - 0) * t) (1 / 2) ∪
        Prod.map id (fun t : ℝ => -Real.exp (-t)) ''
          archBand (fun t => t) (fun t => 0 + (2 - 0) * t) (1 / 2) ∧
      ∀ x : mullerSkeinAlgebra halfPlaneOrientation marks R q,
        x = MullerSkein.mk halfPlaneOrientation marks R q U →
        x * x = MullerSkein.mk halfPlaneOrientation marks R q T := by
  obtain ⟨U, T, hU, hT, h⟩ := MullerAlgebraSanity.exists_mk_uTurn_mul_mk_uTurn R q
  exact ⟨U, T, hU, hT, fun x hx => by rw [hx]; exact h⟩

/-- In the skein algebra of the half-plane with two marked points, the product of the class of
the U-turn with the class of the teardrop, the trivial arc over the closed curve
`t ↦ (t (1 - t), t (1 - t) (1 - 2 t))` at the marked point `(0, 0)`, is zero. -/
theorem mullerSkeinAlgebra_mk_uTurn_mul_mk_teardrop (R : Type*) [CommRing R] (q : Rˣ) :
    ∃ U T : StatedTangle (𝓡∂ 2) marks Unit,
      U.1.1 = archBand (fun t => t) (fun t => 0 + (2 - 0) * t) (1 / 2) ∧
      T.1.1 = archBand (fun t => t * (1 - t) * (1 - 2 * t)) (fun t => 0 + (1 - 0) * t) (1 / 4) ∧
      ∀ x y : mullerSkeinAlgebra halfPlaneOrientation marks R q,
        x = MullerSkein.mk halfPlaneOrientation marks R q U →
        y = MullerSkein.mk halfPlaneOrientation marks R q T → x * y = 0 := by
  obtain ⟨U, T, hU, hT, h⟩ := MullerAlgebraSanity.exists_mk_uTurn_mul_mk_teardrop R q
  exact ⟨U, T, hU, hT, fun x y hx hy => by rw [hx, hy]; exact h⟩

/-- Over the integers modulo `3` at `q = -1`, the skein algebra of the half-plane with two
marked points is not the zero algebra, and the class of the U-turn is not zero in it. -/
theorem mullerSkeinAlgebra_nontrivial_zmod :
    Nontrivial (mullerSkeinAlgebra halfPlaneOrientation marks (ZMod 3) (-1)) ∧
      ∃ U : StatedTangle (𝓡∂ 2) marks Unit,
        U.1.1 = archBand (fun t => t) (fun t => 0 + (2 - 0) * t) (1 / 2) ∧
        ∀ x : mullerSkeinAlgebra halfPlaneOrientation marks (ZMod 3) (-1),
          x = MullerSkein.mk halfPlaneOrientation marks (ZMod 3) (-1) U → x ≠ 0 := by
  obtain ⟨h1, U, hU, hU0⟩ := MullerAlgebraSanity.exists_mk_uTurn_mul_one_ne_zero_zmod
  refine ⟨⟨1, 0, fun h => h1 ?_⟩, U, hU, fun x hx h => hU0 ?_⟩
  · rw [MullerSkein.mul_apply, mul_one]
    exact h
  · rw [MullerSkein.mul_apply, mul_one]
    exact hx.symm.trans h

end Examples

/-! ### Two arcs ending at one marked point -/

section Arcs

/-- The three marked points `(0, -10)`, `(0, -8)`, `(0, 9)` on the boundary line of the closed
half-plane `{x | 0 ≤ x 0}`. -/
def threeMarks : Set (EuclideanHalfSpace 2) :=
  {x | x.val 0 = 0 ∧ (x.val 1 = -10 ∨ x.val 1 = -8 ∨ x.val 1 = 9)}

/-- A cutoff function: it is positive exactly on the open interval `(p, q)` and equal to `1` on
`[p + 1, q - 1]`. -/
noncomputable def cut (p q w : ℝ) : ℝ :=
  Real.smoothTransition (w - p) * Real.smoothTransition (q - w)

/-- The near arc: the ribbon of half-width `1/4` standing vertically over the graph
`x₀ = exp (-smoothAbs x₁) * cut (-8) 9 x₁`, `-8 ≤ x₁ ≤ 9`, with its middle line at the heights
`smoothAbs x₁`, where `smoothAbs x₁` is `|x₁|` for `x₁² ≥ 2` and at least `1` everywhere.  It
joins the marked points `(0, -8)` and `(0, 9)`. -/
def nearRibbon : Set (EuclideanHalfSpace 2 × ℝ) :=
  {x | ∃ w ∈ Icc (-8 : ℝ) 9,
    x.1.val 0 = Real.exp (-smoothAbs w) * cut (-8) 9 w ∧ x.1.val 1 = w ∧
      |x.2 - smoothAbs w| ≤ 1 / 4}

/-- The far arc: the ribbon of half-width `1/4` standing vertically over the graph
`x₀ = exp (smoothAbs x₁) * cut (-10) 9 x₁`, `-10 ≤ x₁ ≤ 9`, with its middle line at the heights
`-smoothAbs x₁`.  It joins the marked points `(0, -10)` and `(0, 9)` and passes outside the near
arc.  The two arcs have the marked point `(0, 9)` in common, where the near arc ends at the
heights around `9` and the far arc at the heights around `-9`. -/
def farRibbon : Set (EuclideanHalfSpace 2 × ℝ) :=
  {x | ∃ w ∈ Icc (-10 : ℝ) 9,
    x.1.val 0 = Real.exp (smoothAbs w) * cut (-10) 9 w ∧ x.1.val 1 = w ∧
      |x.2 - -smoothAbs w| ≤ 1 / 4}

/-- **The first factor ends over the second.**  In the half-plane with the three marked
boundary points `(0, -10)`, `(0, -8)`, `(0, 9)`, the near arc, from `(0, -8)` to `(0, 9)`, the
far arc, from `(0, -10)` to `(0, 9)`, and their union are links; all heights of the near arc are
at least `3/4` and all heights of the far arc are at most `-3/4`.  Over every commutative ring
and at every unit `q`, the product in the skein algebra of the class of the near arc with the
class of the far arc is the class of this union, in which the near arc ends over the far arc at
their common marked point. -/
theorem mullerSkeinAlgebra_mk_near_mul_mk_far (R : Type*) [CommRing R] (q : Rˣ) :
    ∃ A B T : StatedTangle (𝓡∂ 2) threeMarks Unit,
      A.1.1 = nearRibbon ∧ B.1.1 = farRibbon ∧ T.1.1 = nearRibbon ∪ farRibbon ∧
      (∀ x ∈ nearRibbon, 3 / 4 ≤ x.2) ∧ (∀ x ∈ farRibbon, x.2 ≤ -(3 / 4)) ∧
      ∀ x y : mullerSkeinAlgebra halfPlaneOrientation threeMarks R q,
        x = MullerSkein.mk halfPlaneOrientation threeMarks R q A →
        y = MullerSkein.mk halfPlaneOrientation threeMarks R q B →
        x * y = MullerSkein.mk halfPlaneOrientation threeMarks R q T := by
  obtain ⟨A, B, T, hA, hB, hT, h1, h2, h⟩ := MullerAlgebraSanity.exists_mk_near_mul_mk_far R q
  exact ⟨A, B, T, hA, hB, hT, h1, h2, fun x y hx hy => by rw [hx, hy]; exact h⟩

/-- The product in the other order is a different element: over the integers modulo `3` at
`q = -1`, the product in the skein algebra of the class of the far arc with the class of the
near arc is not the class of the union of the two arcs in which the near arc ends over the far
arc. -/
theorem mullerSkeinAlgebra_mk_far_mul_mk_near_ne :
    ∃ A B T : StatedTangle (𝓡∂ 2) threeMarks Unit,
      A.1.1 = nearRibbon ∧ B.1.1 = farRibbon ∧ T.1.1 = nearRibbon ∪ farRibbon ∧
      ∀ x y : mullerSkeinAlgebra halfPlaneOrientation threeMarks (ZMod 3) (-1),
        x = MullerSkein.mk halfPlaneOrientation threeMarks (ZMod 3) (-1) A →
        y = MullerSkein.mk halfPlaneOrientation threeMarks (ZMod 3) (-1) B →
        y * x ≠ MullerSkein.mk halfPlaneOrientation threeMarks (ZMod 3) (-1) T := by
  obtain ⟨A, B, T, hA, hB, hT, h⟩ := MullerAlgebraSanity.exists_mk_far_mul_mk_near_ne
  exact ⟨A, B, T, hA, hB, hT, fun x y hx hy => by rw [hx, hy]; exact h⟩

/-- **The skein algebra is not commutative.**  Over the integers modulo `3` at `q = -1`, the
classes of the near arc and of the far arc do not commute in the skein algebra of the half-plane
with three marked points. -/
theorem mullerSkeinAlgebra_not_commutative_zmod :
    ∃ A B : StatedTangle (𝓡∂ 2) threeMarks Unit, A.1.1 = nearRibbon ∧ B.1.1 = farRibbon ∧
      ∀ x y : mullerSkeinAlgebra halfPlaneOrientation threeMarks (ZMod 3) (-1),
        x = MullerSkein.mk halfPlaneOrientation threeMarks (ZMod 3) (-1) A →
        y = MullerSkein.mk halfPlaneOrientation threeMarks (ZMod 3) (-1) B → x * y ≠ y * x := by
  obtain ⟨A, B, hA, hB, h⟩ := MullerAlgebraSanity.exists_mul_mk_ne_mul_mk_swap
  exact ⟨A, B, hA, hB, fun x y hx hy => by rw [hx, hy]; exact h⟩

/-- **Two arcs ending at one marked point commute up to `q`.**  Over every commutative ring and
at every unit `q`, the product in the skein algebra of the class of the near arc with the class
of the far arc is `q` times their product in the other order. -/
theorem mullerSkeinAlgebra_mk_near_mul_mk_far_eq_smul (R : Type*) [CommRing R] (q : Rˣ) :
    ∃ A B : StatedTangle (𝓡∂ 2) threeMarks Unit, A.1.1 = nearRibbon ∧ B.1.1 = farRibbon ∧
      ∀ x y : mullerSkeinAlgebra halfPlaneOrientation threeMarks R q,
        x = MullerSkein.mk halfPlaneOrientation threeMarks R q A →
        y = MullerSkein.mk halfPlaneOrientation threeMarks R q B →
        x * y = (q : R) • (y * x) := by
  obtain ⟨A, B, hA, hB, h⟩ := MullerAlgebraSanity.exists_mk_near_mul_mk_far_eq_smul R q
  exact ⟨A, B, hA, hB, fun x y hx hy => by rw [hx, hy]; exact h⟩

/-- **The ground ring of the source.**  Over the Laurent polynomials with integer coefficients
in an indeterminate `T`, in the role of `q^(1/2)`, at the unit `q = T²`, the product in the skein
algebra of the class of the near arc with the class of the far arc is `T²` times their product
in the other order. -/
theorem mullerSkeinAlgebra_laurent_mk_near_mul_mk_far :
    ∃ A B : StatedTangle (𝓡∂ 2) threeMarks Unit, A.1.1 = nearRibbon ∧ B.1.1 = farRibbon ∧
      ∀ x y : mullerSkeinAlgebra halfPlaneOrientation threeMarks (LaurentPolynomial ℤ)
          ((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit ^ 2),
        x = MullerSkein.mk halfPlaneOrientation threeMarks (LaurentPolynomial ℤ)
          ((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit ^ 2) A →
        y = MullerSkein.mk halfPlaneOrientation threeMarks (LaurentPolynomial ℤ)
          ((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit ^ 2) B →
        x * y = (LaurentPolynomial.T 2 : LaurentPolynomial ℤ) • (y * x) := by
  obtain ⟨A, B, hA, hB, h⟩ := mullerSkeinAlgebra_mk_near_mul_mk_far_eq_smul
    (LaurentPolynomial ℤ) ((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit ^ 2)
  refine ⟨A, B, hA, hB, fun x y hx hy => (h x y hx hy).trans ?_⟩
  rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, LaurentPolynomial.T_pow]
  rfl

/-- The three marked points contain the end points of the two arcs. -/
theorem pt_mem_threeMarks :
    HalfPlaneBand.pt 0 (-8) ∈ threeMarks ∧ HalfPlaneBand.pt 0 9 ∈ threeMarks ∧
      HalfPlaneBand.pt 0 (-10) ∈ threeMarks ∧ HalfPlaneBand.pt 0 9 ∈ threeMarks := by
  simp [threeMarks, HalfPlaneBand.pt_val_zero, HalfPlaneBand.pt_val_one]

/-- The second coordinates of the three marked points take finitely many values. -/
theorem countable_threeMarks :
    ((fun y : EuclideanHalfSpace 2 => y.val 1) '' threeMarks).Countable := by
  refine (Set.Finite.subset (s := ({-10, -8, 9} : Set ℝ)) (Set.toFinite _) ?_).countable
  rintro _ ⟨y, hy, rfl⟩
  rcases hy.2 with h | h | h <;> simp [h]

/-- **The ground ring of the source: the skein algebra is not commutative.**  Over the Laurent
polynomials with integer coefficients in an indeterminate `T`, in the role of `q^(1/2)`, at the
unit `q = T²`, the classes of the near arc and of the far arc do not commute in the skein algebra
of the half-plane with three marked points; in particular this algebra is not the zero algebra.
The change of coefficients `T ↦ i` to the field with nine elements `𝔽₃[i]`, which sends `q` to
`-1`, tells the two products apart. -/
theorem mullerSkeinAlgebra_laurent_not_commutative :
    ∃ A B : StatedTangle (𝓡∂ 2) threeMarks Unit, A.1.1 = nearRibbon ∧ B.1.1 = farRibbon ∧
      ∀ x y : mullerSkeinAlgebra halfPlaneOrientation threeMarks (LaurentPolynomial ℤ)
          ((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit ^ 2),
        x = MullerSkein.mk halfPlaneOrientation threeMarks (LaurentPolynomial ℤ)
          ((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit ^ 2) A →
        y = MullerSkein.mk halfPlaneOrientation threeMarks (LaurentPolynomial ℤ)
          ((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit ^ 2) B →
        x * y ≠ y * x := by
  refine ⟨HalfPlaneCrossing.nearArc pt_mem_threeMarks, HalfPlaneCrossing.farArc pt_mem_threeMarks,
    HalfPlaneCrossing.nearArc_fst _, HalfPlaneCrossing.farArc_fst _, ?_⟩
  rintro x y rfl rfl h
  have hq : LaurentPolynomial.eval₂ (Int.castRingHom F9) F9.i
      ((((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit ^ 2 : (LaurentPolynomial ℤ)ˣ)) :
        LaurentPolynomial ℤ) = ((F9.i ^ 2 : F9ˣ) : F9) := by
    rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, map_pow, LaurentPolynomial.eval₂_T, zpow_one,
      Units.val_pow_eq_pow_val]
  have hi : ((F9.i ^ 2 : F9ˣ) : F9) = -1 := by
    rw [Units.val_pow_eq_pow_val]
    exact F9.i_sq
  have h1 : MullerSkein.mul halfPlaneOrientation threeMarks (LaurentPolynomial ℤ)
        ((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit ^ 2)
        (MullerSkein.mk _ _ _ _ (HalfPlaneCrossing.nearArc pt_mem_threeMarks))
        (MullerSkein.mk _ _ _ _ (HalfPlaneCrossing.farArc pt_mem_threeMarks)) =
      MullerSkein.mul halfPlaneOrientation threeMarks (LaurentPolynomial ℤ)
        ((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit ^ 2)
        (MullerSkein.mk _ _ _ _ (HalfPlaneCrossing.farArc pt_mem_threeMarks))
        (MullerSkein.mk _ _ _ _ (HalfPlaneCrossing.nearArc pt_mem_threeMarks)) := h
  have h' := congrArg (MullerSkein.baseChange halfPlaneOrientation threeMarks
    (LaurentPolynomial.eval₂ (Int.castRingHom F9) F9.i) hq) h1
  rw [baseChange_mul, baseChange_mul, MullerSkein.baseChange_mk, MullerSkein.baseChange_mk,
    MullerSkein.mul_apply, MullerSkein.mul_apply, MullerSkein.mk_mul_mk,
    MullerSkein.mk_mul_mk] at h'
  exact HalfPlaneCrossing.mk_stack_nearArc_farArc_ne pt_mem_threeMarks countable_threeMarks
    (fun _ hy => hy.1) halfPlaneOrientation hi F9.three_eq_zero h'

end Arcs

end Skein.MullerSkeinAlgebraSanity
