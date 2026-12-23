/-
Tests for the product of the skein algebra of a marked surface.
-/
import Canon.Skein.MullerAlgebra
import Canon.Skein.Stated
import Canon.Skein.TangleAlgebra
import Canon.Lemmas.Skein.MullerAlgebra
import Canon.Lemmas.Skein.MullerEnds
import Canon.Lemmas.Skein.MarkedHalfPlane
import Canon.Lemmas.Skein.HalfPlaneArcOrder
import Canon.Lemmas.Skein.HalfPlaneArcsCommute
import Canon.Lemmas.Skein.TangleAlgebra
import Canon.Lemmas.Skein.StackAbove
import Mathlib.Data.ZMod.Basic

/-!
# Tests for `Skein.MullerSkein.mul`

* Properties: the product of the classes of two tangles is the class of the first stacked above
  the second, the stack being given explicitly: the first tangle is moved to the positive
  heights by `t ↦ exp t`, the second to the negative heights by `t ↦ -exp (-t)`.  In the form of
  the sources: when every point of the first tangle is higher than every point of the second,
  the product is the class of their union, so the two changes of height play no role.  The
  product is the product of the ring structure, it is associative, and the class of the empty
  tangle is a unit on both sides; the structure map of the algebra sends a scalar to the
  corresponding multiple of the class of the empty tangle.  The algebra is a quotient of the
  skein algebra of tangles with ends over the marked points, the two stacking products
  corresponding, and it is that algebra when there are no marked points.
* Real examples, in the half-plane with the two marked boundary points `(0, 0)` and `(0, 1)`,
  the tangles being given by explicit sets of points: the square of the class of the U-turn is
  the class of two parallel U-turns, one above the other; the product of the U-turn with the
  teardrop, which is a trivial arc, is zero; the class of the empty tangle is idempotent.
* Things that fail: when `q + q⁻¹ = 1` over a nontrivial ring, the product of the class of the
  U-turn with the class of the empty tangle is not zero, so the product is not the zero map, and
  the unit is different from zero; this is so over the integers modulo `3` at `q = -1`.
* The product is not commutative.  In the half-plane with the three marked boundary points
  `(0, -10)`, `(0, -8)`, `(0, 9)`, take two arcs ending at the common marked point `(0, 9)`.
  Their product is the class of their union in which the first factor ends above the second;
  the product in the other order is `q⁻¹` times it, and over the integers modulo `3` at
  `q = -1` it is a different element.
-/

namespace Skein.MullerAlgebraSanity

open scoped Manifold ContDiff
open Set

/-! ### Properties -/

section Properties

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (P : Set S) (R : Type*) [CommRing R] (q : Rˣ)

/-- The product of the classes of two tangles is the class of the first stacked above the
second: the tangle whose points are those of the first, moved to the positive heights by
`t ↦ exp t`, and those of the second, moved to the negative heights by `t ↦ -exp (-t)`. -/
theorem mul_mk_mk (T₁ T₂ T : StatedTangle I P Unit)
    (hT : T.1.1 = Prod.map id Real.exp '' T₁.1.1 ∪
      Prod.map id (fun t : ℝ => -Real.exp (-t)) '' T₂.1.1) :
    MullerSkein.mul o P R q (MullerSkein.mk o P R q T₁) (MullerSkein.mk o P R q T₂) =
      MullerSkein.mk o P R q T := by
  obtain rfl : T = T₁.stack T₂ := StatedTangle.ext_of_fst_eq hT
  exact MullerSkein.mk_mul_mk o P R q T₁ T₂

/-- The stack of two tangles is a tangle. -/
theorem exists_mul_mk_mk (T₁ T₂ : StatedTangle I P Unit) :
    ∃ T : StatedTangle I P Unit,
      T.1.1 = Prod.map id Real.exp '' T₁.1.1 ∪
        Prod.map id (fun t : ℝ => -Real.exp (-t)) '' T₂.1.1 ∧
      MullerSkein.mul o P R q (MullerSkein.mk o P R q T₁) (MullerSkein.mk o P R q T₂) =
        MullerSkein.mk o P R q T :=
  ⟨T₁.stack T₂, rfl, MullerSkein.mk_mul_mk o P R q T₁ T₂⟩

/-- The product of the ring structure is the stacking product. -/
theorem mul_eq_mul (x y : MullerSkein o P R q) : MullerSkein.mul o P R q x y = x * y :=
  rfl

/-- **The product as the sources define it.**  If every point of the tangle `T₁` is higher than
every point of the tangle `T₂`, and `T` is the tangle made of the two, then the product of the
classes of `T₁` and `T₂` is the class of `T`: the product of two tangles, the first of which lies
above the second, is their union.  So the product does not depend on the two changes of height
by which the definition stacks. -/
theorem mul_mk_mk_of_lt (T₁ T₂ T : StatedTangle I P Unit)
    (h : ∀ p ∈ T₁.1.1, ∀ p' ∈ T₂.1.1, p'.2 < p.2) (hT : T.1.1 = T₁.1.1 ∪ T₂.1.1)
    (hT' : ∀ l, T.1.2 l = T₁.1.2 l ∪ T₂.1.2 l) :
    MullerSkein.mul o P R q (MullerSkein.mk o P R q T₁) (MullerSkein.mk o P R q T₂) =
      MullerSkein.mk o P R q T := by
  rw [mul_eq_mul, MullerSkein.mk_mul_mk]
  exact MullerSkein.mk_eq_of_isotopic o P R q (StatedTangle.stack_isotopic_union
    (fun p hp p' hp' _ => h p hp p' hp') (fun p hp p' hp' _ _ _ => h p hp p' hp')
    (Prod.ext hT (funext hT')))

/-- The stacking product is associative. -/
theorem mul_mul (x y z : MullerSkein o P R q) :
    MullerSkein.mul o P R q (MullerSkein.mul o P R q x y) z =
      MullerSkein.mul o P R q x (MullerSkein.mul o P R q y z) :=
  mul_assoc x y z

/-- The class of the empty tangle is a left unit of the stacking product. -/
theorem mk_empty_mul (T₀ : StatedTangle I P Unit) (hT₀ : T₀.1.1 = ∅) (x : MullerSkein o P R q) :
    MullerSkein.mul o P R q (MullerSkein.mk o P R q T₀) x = x := by
  obtain rfl : T₀ = StatedTangle.empty I P Unit := StatedTangle.ext_of_fst_eq hT₀
  exact one_mul x

/-- The class of the empty tangle is a right unit of the stacking product. -/
theorem mul_mk_empty (T₀ : StatedTangle I P Unit) (hT₀ : T₀.1.1 = ∅) (x : MullerSkein o P R q) :
    MullerSkein.mul o P R q x (MullerSkein.mk o P R q T₀) = x := by
  obtain rfl : T₀ = StatedTangle.empty I P Unit := StatedTangle.ext_of_fst_eq hT₀
  exact mul_one x

/-- The unit of the ring structure is the class of the empty tangle, and every product with it
is computed by the stacking product. -/
theorem one_eq_mk (T₀ : StatedTangle I P Unit) (hT₀ : T₀.1.1 = ∅) (x : MullerSkein o P R q) :
    (1 : MullerSkein o P R q) = MullerSkein.mk o P R q T₀ ∧
      MullerSkein.mul o P R q 1 x = x := by
  obtain rfl : T₀ = StatedTangle.empty I P Unit := StatedTangle.ext_of_fst_eq hT₀
  exact ⟨rfl, one_mul x⟩

/-- The structure map of the algebra sends a scalar `r` to `r` times the class of the empty
tangle, and the product with it is the scalar multiple. -/
theorem algebraMap_mul (T₀ : StatedTangle I P Unit) (hT₀ : T₀.1.1 = ∅) (r : R)
    (x : MullerSkein o P R q) :
    algebraMap R (MullerSkein o P R q) r = r • MullerSkein.mk o P R q T₀ ∧
      MullerSkein.mul o P R q (algebraMap R (MullerSkein o P R q) r) x = r • x := by
  obtain rfl : T₀ = StatedTangle.empty I P Unit := StatedTangle.ext_of_fst_eq hT₀
  refine ⟨MullerSkein.algebraMap_apply o P R q r, ?_⟩
  rw [mul_eq_mul, ← Algebra.smul_def]

/-- A product one of whose factors is the class of a tangle with a trivial arc is zero. -/
theorem mul_mk_eq_zero {T T' : StatedTangle I P Unit} (h : T.IsContractibleArcUnion T')
    (x : MullerSkein o P R q) :
    MullerSkein.mul o P R q x (MullerSkein.mk o P R q T') = 0 ∧
      MullerSkein.mul o P R q (MullerSkein.mk o P R q T') x = 0 := by
  rw [MullerSkein.mk_contractibleArc o P R q h]
  exact ⟨map_zero _, LinearMap.map_zero₂ _ _⟩

/-- The skein algebra of the marked surface is a quotient of the skein algebra of tangles with
ends over the marked points: the map which sends the class of a tangle in the skein algebra of
tangles to its class in the skein algebra of the marked surface is a surjective map of algebras,
so the two stacking products correspond. -/
theorem exists_algHom_tangleSkein :
    ∃ π : TangleSkein o P Unit R q →ₐ[R] MullerSkein o P R q, Function.Surjective π ∧
      (∀ T, π (TangleSkein.mk o P Unit R q T) = MullerSkein.mk o P R q T) ∧
      ∀ x y, π (TangleSkein.mul o P Unit R q x y) = MullerSkein.mul o P R q (π x) (π y) := by
  have hle : TangleSkein.relSubmodule o P Unit R q ≤ mullerSubmodule o P R q :=
    Submodule.span_mono subset_union_left
  let π₀ : TangleSkein o P Unit R q →ₗ[R] MullerSkein o P R q :=
    Submodule.mapQ (TangleSkein.relSubmodule o P Unit R q) (mullerSubmodule o P R q) LinearMap.id hle
  have hmk : ∀ T, π₀ (TangleSkein.mk o P Unit R q T) = MullerSkein.mk o P R q T := fun T => rfl
  have hmul : ∀ x y, π₀ (x * y) = π₀ x * π₀ y := by
    intro x
    refine TangleSkein.induction_on o P Unit R q x (p := fun x => ∀ y, π₀ (x * y) = π₀ x * π₀ y)
      (fun T₁ y => ?_) (fun y => by rw [zero_mul, map_zero, zero_mul])
      (fun x x' hx hx' y => by rw [add_mul, map_add, hx, hx', map_add, add_mul])
      (fun r x hx y => by rw [smul_mul_assoc, map_smul, hx, map_smul, smul_mul_assoc])
    refine TangleSkein.induction_on o P Unit R q y
      (p := fun y => π₀ (TangleSkein.mk o P Unit R q T₁ * y) =
        π₀ (TangleSkein.mk o P Unit R q T₁) * π₀ y)
      (fun T₂ => ?_) (by rw [mul_zero, map_zero, mul_zero])
      (fun y y' hy hy' => by rw [mul_add, map_add, hy, hy', map_add, mul_add])
      (fun r y hy => by rw [mul_smul_comm, map_smul, hy, map_smul, mul_smul_comm])
    rw [TangleSkein.mk_mul_mk, hmk, hmk, hmk, MullerSkein.mk_mul_mk]
  have hone : π₀ 1 = 1 := by
    rw [TangleSkein.one_def, hmk, MullerSkein.one_def]
  refine ⟨AlgHom.ofLinearMap π₀ hone hmul, ?_, hmk, hmul⟩
  intro y
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  exact ⟨Submodule.Quotient.mk x, rfl⟩

/-- The notion of the source for a surface without marked points: the skein algebra of the
marked surface is then the skein algebra of framed links in the thickened surface, with its
stacking product. -/
theorem exists_algEquiv_tangleSkein :
    ∃ e : TangleSkein o (∅ : Set S) Unit R q ≃ₐ[R] MullerSkein o (∅ : Set S) R q,
      (∀ T, e (TangleSkein.mk o ∅ Unit R q T) = MullerSkein.mk o ∅ R q T) ∧
      ∀ x y, e (TangleSkein.mul o ∅ Unit R q x y) = MullerSkein.mul o ∅ R q (e x) (e y) := by
  obtain ⟨π, hπ, hmk, hmul⟩ := exists_algHom_tangleSkein o (∅ : Set S) R q
  have h : TangleSkein.relSubmodule o (∅ : Set S) Unit R q = mullerSubmodule o ∅ R q := by
    rw [TangleSkein.relSubmodule, mullerSubmodule, mullerRelators]
    congr 1
    refine (union_eq_left.2 ?_).symm
    rintro x ⟨T, T', ⟨n, m, c, a, σ, j, D, -, -, -, -, htop, -⟩, -⟩
    exact ((htop 0 ⟨le_rfl, zero_le_one⟩).2).elim
  let e₀ : TangleSkein o (∅ : Set S) Unit R q ≃ₗ[R] MullerSkein o (∅ : Set S) R q :=
    Submodule.quotEquivOfEq _ _ h
  have he : ∀ x, π x = e₀ x := by
    intro x
    refine TangleSkein.induction_on o ∅ Unit R q x (p := fun x => π x = e₀ x)
      (fun T => hmk T) (by rw [map_zero, map_zero])
      (fun x y hx hy => by rw [map_add, map_add, hx, hy])
      (fun r x hx => by rw [map_smul, map_smul, hx])
  have hinj : Function.Injective π := fun x y hxy =>
    e₀.injective (by rw [← he, ← he, hxy])
  exact ⟨AlgEquiv.ofBijective π ⟨hinj, hπ⟩, hmk, hmul⟩

end Properties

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

/-- The square of the class of the U-turn, the arc over the curve `t ↦ (t (1 - t), t)` from the
marked point `(0, 0)` at height `0` to the marked point `(0, 1)` at height `2`, is the class of
two parallel U-turns: one at the heights `exp h` and one at the heights `-exp (-h)`, where `h`
runs through the heights of the U-turn. -/
theorem exists_mk_uTurn_mul_mk_uTurn (R : Type*) [CommRing R] (q : Rˣ) :
    ∃ U T : StatedTangle (𝓡∂ 2) marks Unit,
      U.1.1 = archBand (fun t => t) (fun t => 0 + (2 - 0) * t) (1 / 2) ∧
      T.1.1 = Prod.map id Real.exp '' archBand (fun t => t) (fun t => 0 + (2 - 0) * t) (1 / 2) ∪
        Prod.map id (fun t : ℝ => -Real.exp (-t)) ''
          archBand (fun t => t) (fun t => 0 + (2 - 0) * t) (1 / 2) ∧
      MullerSkein.mul halfPlaneOrientation marks R q
        (MullerSkein.mk halfPlaneOrientation marks R q U)
        (MullerSkein.mk halfPlaneOrientation marks R q U) =
          MullerSkein.mk halfPlaneOrientation marks R q T := by
  have hU : (MarkedHalfPlane.uTurn 0 2 (by norm_num)).1.1 =
      archBand (fun t => t) (fun t => 0 + (2 - 0) * t) (1 / 2) :=
    MarkedHalfPlane.arcTangle_arch_fst _ () ()
  refine ⟨MarkedHalfPlane.uTurn 0 2 (by norm_num), (MarkedHalfPlane.uTurn 0 2 (by norm_num)).stack
    (MarkedHalfPlane.uTurn 0 2 (by norm_num)), hU, ?_, MullerSkein.mk_mul_mk _ _ R q _ _⟩
  rw [← hU]
  rfl

/-- The product of the class of the U-turn with the class of the teardrop, the trivial arc over
the closed curve `t ↦ (t (1 - t), t (1 - t) (1 - 2 t))` at the marked point `(0, 0)`, is zero. -/
theorem exists_mk_uTurn_mul_mk_teardrop (R : Type*) [CommRing R] (q : Rˣ) :
    ∃ U T : StatedTangle (𝓡∂ 2) marks Unit,
      U.1.1 = archBand (fun t => t) (fun t => 0 + (2 - 0) * t) (1 / 2) ∧
      T.1.1 = archBand (fun t => t * (1 - t) * (1 - 2 * t)) (fun t => 0 + (1 - 0) * t) (1 / 4) ∧
      MullerSkein.mul halfPlaneOrientation marks R q
        (MullerSkein.mk halfPlaneOrientation marks R q U)
        (MullerSkein.mk halfPlaneOrientation marks R q T) = 0 :=
  ⟨MarkedHalfPlane.uTurn 0 2 (by norm_num), MarkedHalfPlane.teardrop,
    MarkedHalfPlane.arcTangle_arch_fst _ () (), MarkedHalfPlane.arcTangle_arch_fst _ () (),
    (mul_mk_eq_zero halfPlaneOrientation marks R q MarkedHalfPlane.exists_teardrop_disc _).1⟩

/-- The class of the empty tangle of the marked half-plane is idempotent. -/
theorem mul_mk_empty_mk_empty (R : Type*) [CommRing R] (q : Rˣ)
    (T₀ : StatedTangle (𝓡∂ 2) marks Unit) (hT₀ : T₀.1.1 = ∅) :
    MullerSkein.mul halfPlaneOrientation marks R q
      (MullerSkein.mk halfPlaneOrientation marks R q T₀)
      (MullerSkein.mk halfPlaneOrientation marks R q T₀) =
        MullerSkein.mk halfPlaneOrientation marks R q T₀ :=
  mk_empty_mul halfPlaneOrientation marks R q T₀ hT₀ _

/-- When `q + q⁻¹ = 1` over a nontrivial ring, the product of the class of the U-turn with the
class of the empty tangle is not zero: the stacking product is not the zero map. -/
theorem exists_mk_uTurn_mul_mk_empty_ne_zero (R : Type*) [CommRing R] [Nontrivial R] (q : Rˣ)
    (hq : (q : R) + ((q⁻¹ : Rˣ) : R) = 1) (T₀ : StatedTangle (𝓡∂ 2) marks Unit)
    (hT₀ : T₀.1.1 = ∅) :
    ∃ U : StatedTangle (𝓡∂ 2) marks Unit,
      U.1.1 = archBand (fun t => t) (fun t => 0 + (2 - 0) * t) (1 / 2) ∧
      MullerSkein.mul halfPlaneOrientation marks R q
        (MullerSkein.mk halfPlaneOrientation marks R q U)
        (MullerSkein.mk halfPlaneOrientation marks R q T₀) ≠ 0 := by
  have : T2Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  refine ⟨MarkedHalfPlane.uTurn 0 2 (by norm_num), MarkedHalfPlane.arcTangle_arch_fst _ () (), ?_⟩
  rw [mul_mk_empty halfPlaneOrientation marks R q T₀ hT₀]
  exact MullerSkein.mk_ne_zero_of_hasSimpleEnds halfPlaneOrientation marks hq
    (MarkedHalfPlane.uTurn_hasSimpleEnds 0 2 (by norm_num))

/-- When `q + q⁻¹ = 1` over a nontrivial ring, the unit of the skein algebra of the marked
half-plane is different from zero. -/
theorem one_ne_zero_of_add_inv (R : Type*) [CommRing R] [Nontrivial R] (q : Rˣ)
    (hq : (q : R) + ((q⁻¹ : Rˣ) : R) = 1) :
    MullerSkein.mul halfPlaneOrientation marks R q 1 1 ≠ 0 := by
  have : T2Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  rw [mul_eq_mul, mul_one]
  exact MullerSkein.mk_ne_zero_of_hasSimpleEnds halfPlaneOrientation marks hq
    (StatedTangle.hasSimpleEnds_of_forall_eq_empty fun _ => rfl)

/-- Such a ring exists: over the integers modulo `3` at `q = -1`, where `q + q⁻¹ = 1`, the unit
of the skein algebra of the marked half-plane is different from zero, and so is the product of
the class of the U-turn with the unit. -/
theorem exists_mk_uTurn_mul_one_ne_zero_zmod :
    MullerSkein.mul halfPlaneOrientation marks (ZMod 3) (-1) 1 1 ≠ 0 ∧
      ∃ U : StatedTangle (𝓡∂ 2) marks Unit,
        U.1.1 = archBand (fun t => t) (fun t => 0 + (2 - 0) * t) (1 / 2) ∧
        MullerSkein.mul halfPlaneOrientation marks (ZMod 3) (-1)
          (MullerSkein.mk halfPlaneOrientation marks (ZMod 3) (-1) U) 1 ≠ 0 :=
  ⟨one_ne_zero_of_add_inv (ZMod 3) (-1) (by decide),
    exists_mk_uTurn_mul_mk_empty_ne_zero (ZMod 3) (-1) (by decide)
      (StatedTangle.empty (𝓡∂ 2) marks Unit) rfl⟩

end Examples

/-! ### Two arcs ending at one marked point: the product is not commutative -/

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
joins the marked points `(0, -8)` and `(0, 9)`, and all its heights are at least `3/4`. -/
def nearRibbon : Set (EuclideanHalfSpace 2 × ℝ) :=
  {x | ∃ w ∈ Icc (-8 : ℝ) 9,
    x.1.val 0 = Real.exp (-smoothAbs w) * cut (-8) 9 w ∧ x.1.val 1 = w ∧
      |x.2 - smoothAbs w| ≤ 1 / 4}

/-- The far arc: the ribbon of half-width `1/4` standing vertically over the graph
`x₀ = exp (smoothAbs x₁) * cut (-10) 9 x₁`, `-10 ≤ x₁ ≤ 9`, with its middle line at the heights
`-smoothAbs x₁`.  It joins the marked points `(0, -10)` and `(0, 9)`, passes outside the near
arc, and all its heights are at most `-3/4`.  The two arcs have the marked point `(0, 9)` in
common, where the near arc ends at the heights around `9` and the far arc at the heights around
`-9`. -/
def farRibbon : Set (EuclideanHalfSpace 2 × ℝ) :=
  {x | ∃ w ∈ Icc (-10 : ℝ) 9,
    x.1.val 0 = Real.exp (smoothAbs w) * cut (-10) 9 w ∧ x.1.val 1 = w ∧
      |x.2 - -smoothAbs w| ≤ 1 / 4}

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

/-- **The product of two arcs ending at one marked point.**  In the half-plane with the three
marked points `(0, -10)`, `(0, -8)`, `(0, 9)`, the near arc, from `(0, -8)` to `(0, 9)`, the far
arc, from `(0, -10)` to `(0, 9)`, and their union are tangles; all heights of the near arc are
at least `3/4` and all heights of the far arc are at most `-3/4`.  Over every commutative ring
and at every unit `q`, the product of the class of the near arc with the class of the far arc is
the class of this union, in which the near arc ends above the far arc over their common marked
point: the first factor of a product is the upper one. -/
theorem exists_mk_near_mul_mk_far (R : Type*) [CommRing R] (q : Rˣ) :
    ∃ A B T : StatedTangle (𝓡∂ 2) threeMarks Unit,
      A.1.1 = nearRibbon ∧ B.1.1 = farRibbon ∧ T.1.1 = nearRibbon ∪ farRibbon ∧
      (∀ x ∈ nearRibbon, 3 / 4 ≤ x.2) ∧ (∀ x ∈ farRibbon, x.2 ≤ -(3 / 4)) ∧
      MullerSkein.mul halfPlaneOrientation threeMarks R q
        (MullerSkein.mk halfPlaneOrientation threeMarks R q A)
        (MullerSkein.mk halfPlaneOrientation threeMarks R q B) =
          MullerSkein.mk halfPlaneOrientation threeMarks R q T := by
  refine ⟨HalfPlaneCrossing.nearArc pt_mem_threeMarks, HalfPlaneCrossing.farArc pt_mem_threeMarks,
    HalfPlaneCrossing.zeroTangle le_rfl HalfPlaneCrossing.half_lt_abs_nine_sub_ten
      pt_mem_threeMarks () () () (),
    HalfPlaneCrossing.nearArc_fst _, HalfPlaneCrossing.farArc_fst _,
    HalfPlaneCrossing.zeroTangle_fst _ _ _ () () () (), ?_, ?_, ?_⟩
  · rintro x ⟨w, -, -, -, h⟩
    have h1 := one_le_smoothAbs w
    have h2 := abs_le.1 h
    linarith
  · rintro x ⟨w, -, -, -, h⟩
    have h1 := one_le_smoothAbs w
    have h2 := abs_le.1 h
    linarith
  · rw [mul_eq_mul, MullerSkein.mk_mul_mk]
    exact MullerSkein.mk_eq_of_isotopic _ _ _ _
      (HalfPlaneCrossing.stack_nearArc_farArc_isotopic pt_mem_threeMarks)

/-- The product in the other order is a different element.  Over the integers modulo `3` at
`q = -1`, the product of the class of the far arc with the class of the near arc is not the
class of the union of the two arcs, in which the near arc ends above the far arc: in this
product it is the far arc which ends above the near arc over their common marked point. -/
theorem exists_mk_far_mul_mk_near_ne :
    ∃ A B T : StatedTangle (𝓡∂ 2) threeMarks Unit,
      A.1.1 = nearRibbon ∧ B.1.1 = farRibbon ∧ T.1.1 = nearRibbon ∪ farRibbon ∧
      MullerSkein.mul halfPlaneOrientation threeMarks (ZMod 3) (-1)
        (MullerSkein.mk halfPlaneOrientation threeMarks (ZMod 3) (-1) B)
        (MullerSkein.mk halfPlaneOrientation threeMarks (ZMod 3) (-1) A) ≠
          MullerSkein.mk halfPlaneOrientation threeMarks (ZMod 3) (-1) T := by
  refine ⟨HalfPlaneCrossing.nearArc pt_mem_threeMarks, HalfPlaneCrossing.farArc pt_mem_threeMarks,
    HalfPlaneCrossing.zeroTangle le_rfl HalfPlaneCrossing.half_lt_abs_nine_sub_ten
      pt_mem_threeMarks () () () (),
    HalfPlaneCrossing.nearArc_fst _, HalfPlaneCrossing.farArc_fst _,
    HalfPlaneCrossing.zeroTangle_fst _ _ _ () () () (), ?_⟩
  rw [mul_eq_mul, MullerSkein.mk_mul_mk]
  exact HalfPlaneCrossing.mk_stack_farArc_nearArc_ne_mk_zeroTangle pt_mem_threeMarks
    countable_threeMarks (fun _ hy => hy.1) halfPlaneOrientation (by decide) (by decide)

/-- **The stacking product is not commutative.**  Over the integers modulo `3` at `q = -1`, the
products of the class of the near arc and the class of the far arc in the two orders are
different. -/
theorem exists_mul_mk_ne_mul_mk_swap :
    ∃ A B : StatedTangle (𝓡∂ 2) threeMarks Unit, A.1.1 = nearRibbon ∧ B.1.1 = farRibbon ∧
      MullerSkein.mul halfPlaneOrientation threeMarks (ZMod 3) (-1)
        (MullerSkein.mk halfPlaneOrientation threeMarks (ZMod 3) (-1) A)
        (MullerSkein.mk halfPlaneOrientation threeMarks (ZMod 3) (-1) B) ≠
      MullerSkein.mul halfPlaneOrientation threeMarks (ZMod 3) (-1)
        (MullerSkein.mk halfPlaneOrientation threeMarks (ZMod 3) (-1) B)
        (MullerSkein.mk halfPlaneOrientation threeMarks (ZMod 3) (-1) A) := by
  refine ⟨HalfPlaneCrossing.nearArc pt_mem_threeMarks, HalfPlaneCrossing.farArc pt_mem_threeMarks,
    HalfPlaneCrossing.nearArc_fst _, HalfPlaneCrossing.farArc_fst _, ?_⟩
  rw [mul_eq_mul, mul_eq_mul, MullerSkein.mk_mul_mk, MullerSkein.mk_mul_mk]
  exact HalfPlaneCrossing.mk_stack_nearArc_farArc_ne pt_mem_threeMarks countable_threeMarks
    (fun _ hy => hy.1) halfPlaneOrientation (by decide) (by decide)

/-- **Two arcs ending at one marked point commute up to `q`.**  Over every commutative ring and
at every unit `q`, the product of the class of the near arc with the class of the far arc is `q`
times their product in the other order. -/
theorem exists_mk_near_mul_mk_far_eq_smul (R : Type*) [CommRing R] (q : Rˣ) :
    ∃ A B : StatedTangle (𝓡∂ 2) threeMarks Unit, A.1.1 = nearRibbon ∧ B.1.1 = farRibbon ∧
      MullerSkein.mul halfPlaneOrientation threeMarks R q
        (MullerSkein.mk halfPlaneOrientation threeMarks R q A)
        (MullerSkein.mk halfPlaneOrientation threeMarks R q B) =
      (q : R) • MullerSkein.mul halfPlaneOrientation threeMarks R q
        (MullerSkein.mk halfPlaneOrientation threeMarks R q B)
        (MullerSkein.mk halfPlaneOrientation threeMarks R q A) :=
  ⟨HalfPlaneCrossing.nearArc pt_mem_threeMarks, HalfPlaneCrossing.farArc pt_mem_threeMarks,
    HalfPlaneCrossing.nearArc_fst _, HalfPlaneCrossing.farArc_fst _,
    HalfPlaneCrossing.mk_nearArc_mul_mk_farArc pt_mem_threeMarks countable_threeMarks R q⟩

end Arcs

end Skein.MullerAlgebraSanity
