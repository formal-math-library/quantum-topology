/-
Tests for the classical trace homomorphism.
-/
import Canon.Teichmuller.ClassicalTrace
import Canon.Teichmuller.HolonomyLift.Sanity
import Canon.Teichmuller.Shear.Sanity
import Canon.Teichmuller.ShearEvaluation.Sanity
import Canon.Lemmas.Checks.VerticalKnotOverCurve
import Canon.Lemmas.FurtherNotions.ClassicalTrace.Components
import Canon.Lemmas.Skein.BalancedFraction
import Canon.Lemmas.Teichmuller.AnnulusHolonomy
import Canon.Lemmas.Teichmuller.AnnulusKnot
import Canon.Lemmas.Teichmuller.AnnulusShear
import Canon.Lemmas.Teichmuller.CoveringChange
import Canon.Lemmas.Teichmuller.CuspLoop
import Canon.Lemmas.Teichmuller.ShearSeparation
import Canon.Lemmas.Teichmuller.SphereCircle
import Canon.Lemmas.Teichmuller.SphereShear
import Canon.Lemmas.Teichmuller.SphereSurface
import Canon.Lemmas.Teichmuller.SquareCircle
import Canon.Lemmas.Teichmuller.SquareHolonomy

/-!
# Tests for the classical trace

The existence of the classical trace is a theorem of Bonahon and Wong, so the tests are about
what the definition forces, on its five levels.

The trace along a closed curve.  Values: `-2` along a circle that bounds a disc, and along every
simple closed curve of the hyperbolic plane, `2` along the same circle run twice,
`exp (ℓ / 2) + exp (-ℓ / 2)` along a closed geodesic of length `ℓ`, `2` along a horocycle around
a cusp; `-2`, for every hyperbolic structure, along a closed curve with a closed lift whose
development is simple, as a small circle bounding an embedded disc has.  Properties: the trace
is determined by the curve and does not change with its direction.  Failure: a constant curve
has no trace.

The metrics of one component.  On a connected surface they are the metrics of the surface that
have shear coordinates.  Every component of a triangulated surface has metrics, and their shear
coordinates are any positive numbers that are `1` on the boundary edges of the component.

The expression of the trace along a curve, for one structure.  Two real examples of the data.
The square cut by a diagonal, with its developments in the upper half-plane, whose shear
coordinates are `t` on the diagonal and `1` on the sides, for every `t > 0`, carries a loop
developed onto a hyperbolic circle: the constant `-2` expresses the trace along it.  The annulus
cut into two triangles has, for all `ℓ > 0` and `β`, a structure on its universal covering
space whose holonomy along the core loop is the dilation `z ↦ exp ℓ * z`.  These structures fill
the plane of the shear coordinates of the annulus, the trace along the core loop is
`exp (ℓ / 2) + exp (-ℓ / 2)`, and the polynomial `Z₀ Z₁ + Z₀⁻¹ Z₁ + Z₀⁻¹ Z₁⁻¹` that Lemma 4 of
the source gives for this loop expresses the trace for all of them.  The state sum with the two
turns exchanged, which is also what the inverses of the coordinates would give, and the same
polynomial in the coordinates themselves instead of their square roots, do not.  A curve without
a trace imposes no condition, nor does a structure without shear coordinates: the square pushed
up by `i`, whose faces are not developed onto ideal triangles, is one, and every polynomial
expresses the trace along its loop, which can only be `-2`.

The polynomial of a knot.  A real instance: the constant `-2` expresses the trace along the knot
over the loop of the square, for all hyperbolic structures with shear coordinates, all universal
covering spaces and all closed curves under the knot; such a curve has a simple closed lift in a
lifted face, which the developing map sends injectively onto an ideal triangle of the hyperbolic
plane, and the tangent of a simple closed curve makes one turn.  The polynomials that express the
trace along this knot are exactly those with the value `-2` at the coordinates above, for every
`t > 0`; the constant `2` is not such a polynomial, nor is `-2 Z₀²`, which has the right value
for `t = 1` alone.  A polynomial that expresses the trace along the knot over the core loop of
the annulus takes the values of the polynomial of Lemma 4 at all the shear coordinates of the
annulus, and among the polynomials in the generators of the interior edges it can only be that
one; no constant is such a polynomial, nor is the state sum with the two turns exchanged.  A
tangle that is not a knot with vertical framing imposes no condition.

The homomorphism, for a surface without boundary.  For the complete metric of a uniformised
surface the definition gives the statement of the source.  Properties: two classical traces send
a knot to polynomials with the same values; the value on a product of two knots is the product
of the traces; a homomorphism with another value on a knot, at the shear coordinates of some
structure, is not a classical trace.  Outside the source's surfaces, which are connected: on two
disjoint surfaces a classical trace computes the traces of all metrics of the first one, so that on
two disjoint spheres with three punctures it has the value `2` on a knot round a puncture, and on
the empty surface every homomorphism is a classical trace.

The codomain.  The introduction of the source maps into the square root fraction algebra
`Ẑ¹_λ` and asks a Laurent polynomial as value, its Theorem 1 maps into `Z¹_λ`: a homomorphism
into the fractions whose values are Laurent polynomials is the composite of exactly one
homomorphism into the balanced Laurent polynomials with the inclusion, and conversely.  The
polynomial of Lemma 4 for the core loop of the annulus lies in both algebras.

The sphere with three punctures, a surface of the source: glued from two ideal triangles along
their three sides, it has no boundary.  Its complete metric, seen on the upper half-plane, has
the shear coordinates `1, 1, 1` and no others.  Two loops are tested.  A hyperbolic circle
inside a face covers a loop along which the trace is `-2` and which carries a knot with vertical
framing: every classical trace of the sphere with three punctures sends this knot to a
polynomial with the value `-2` at `1, 1, 1`, and the square of its class to one with the value
`4`.  This is the value of the source on a small circle, and also that of the factor
`-(A² + A⁻²)` of the relation of the trivial knot at `A = 1`.  The second loop goes round a
puncture, through the two faces: it is covered by a curve of the upper half-plane that the
translation `z ↦ z + 2` moves along itself, and the lift of the holonomy along it is the matrix
of this translation, with the entries `1, 2, 0, 1` and the trace `2`.  In Lemma 3 of the source
a curve that crosses two edges and turns twice to the same side has, for the shear parameters
`1`, the square of a unipotent matrix, of trace `2`.  So every classical trace sends the knot
over this loop to a polynomial with the value `2` at `1, 1, 1`: it does not send the two knots
to the same polynomial, and a homomorphism that sends the knot round the puncture to the
constant `-2`, the trace with the other sign, or to the unit is not a classical trace.  The
square and the annulus have boundary: what a classical trace does on a knot is tested on them
one level below, on the polynomial of a knot.
-/

namespace Teichmuller

namespace ClassicalTraceSanity

open UpperHalfPlane MulOpposite IsClassicalTrace
open scoped Manifold ContDiff MatrixGroups

universe u

/-! ### The trace along a closed curve -/

/-- The source's value: along a circle that bounds a disc, here a circle of the hyperbolic
plane, the trace of the lift of the holonomy is `-2`. -/
theorem isTraceAlong_circle (v : ℝ) :
    IsTraceAlong (id : ℍ → ℍ) (id : ℍ → ℍ) HolonomyLiftSanity.circle v ↔ v = -2 := by
  constructor
  · rintro ⟨M, hM, rfl⟩
    exact HolonomyLiftSanity.trace_circle M hM
  · rintro rfl
    exact ⟨-1, HolonomyLiftSanity.isHolonomyLift_circle, by simp⟩

/-- Along every simple closed immersed curve of the hyperbolic plane the trace of the lift of
the holonomy is `-2`, as along a circle: the tangent of a simple closed curve makes one full
turn.  So the sign of the trace is not a convention attached to the circle. -/
theorem isTraceAlong_simple (γ : ℝ → ℍ) (hinj : Set.InjOn γ (Set.Ico 0 1)) (v : ℝ)
    (h : IsTraceAlong (id : ℍ → ℍ) (id : ℍ → ℍ) γ v) : v = -2 := by
  obtain ⟨M, ⟨-, hper, c, -, hc, hsm, hreg, hM⟩, rfl⟩ := h
  obtain rfl : c = γ := funext hc
  rw [IsTangentLift.eq_neg_one hsm hreg hper hinj hM]
  simp

/-- Along the same circle run twice the trace is `2`: the sign records the number of turns of
the tangent. -/
theorem isTraceAlong_doubleCircle (v : ℝ) :
    IsTraceAlong (id : ℍ → ℍ) (id : ℍ → ℍ) HolonomyLiftSanity.doubleCircle v ↔ v = 2 := by
  constructor
  · rintro ⟨M, hM, rfl⟩
    rw [HolonomyLiftSanity.isHolonomyLift_id_unique _ M 1 hM
      HolonomyLiftSanity.isHolonomyLift_doubleCircle]
    simp
  · rintro rfl
    exact ⟨1, HolonomyLiftSanity.isHolonomyLift_doubleCircle, by simp⟩

/-- Along a closed geodesic of length `ℓ`, the image of the vertical half-line through `i` in
the quotient of the upper half-plane by the dilation `z ↦ exp ℓ * z`, the trace is
`exp (ℓ / 2) + exp (-(ℓ / 2))`. -/
theorem isTraceAlong_geodesic (ℓ : ℝ) (hℓ : ℓ ≠ 0) (v : ℝ) :
    IsTraceAlong (Quotient.mk (MulAction.orbitRel (Subgroup.zpowers (dil (ℓ / 2))) ℍ))
        (id : ℍ → ℍ) (fun t => Quotient.mk _ (dil (ℓ / 2 * t) • UpperHalfPlane.I)) v ↔
      v = Real.exp (ℓ / 2) + Real.exp (-(ℓ / 2)) := by
  have h := HolonomyLiftSanity.isHolonomyLift_geodesic ℓ hℓ
  constructor
  · rintro ⟨M, hM, rfl⟩
    rw [HolonomyLiftSanity.isHolonomyLift_trace_eq _ _ _ _ M h hM,
      HolonomyLiftSanity.trace_dil]
  · rintro rfl
    exact ⟨_, h, (HolonomyLiftSanity.trace_dil _).symm⟩

/-- Along a horocycle around a cusp, the image of the horizontal line through `i` in the
quotient of the upper half-plane by the translation `z ↦ z + 1`, the trace is `2`. -/
theorem isTraceAlong_horocycle (v : ℝ) :
    IsTraceAlong (Quotient.mk (MulAction.orbitRel (Subgroup.zpowers (trans 1)) ℍ))
        (id : ℍ → ℍ) (fun t => Quotient.mk _ (trans t • UpperHalfPlane.I)) v ↔ v = 2 := by
  have h := HolonomyLiftSanity.isHolonomyLift_horocycle
  constructor
  · rintro ⟨M, hM, rfl⟩
    rw [HolonomyLiftSanity.isHolonomyLift_trace_eq _ _ _ _ M h hM,
      HolonomyLiftSanity.trace_trans]
  · rintro rfl
    exact ⟨_, h, (HolonomyLiftSanity.trace_trans _).symm⟩

section Curve

variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] {π : X → S} {dev : X → ℍ}
  {γ : ℝ → S} {v v' : ℝ}

/-- The trace is determined by the closed curve: it does not depend on the lift of the curve to
the covering space. -/
theorem isTraceAlong_unique (h : IsTraceAlong π dev γ v) (h' : IsTraceAlong π dev γ v') :
    v = v' := by
  obtain ⟨M, hM, rfl⟩ := h
  obtain ⟨M', hM', rfl⟩ := h'
  exact (HolonomyLiftSanity.isHolonomyLift_trace_eq π dev γ M M' hM hM').symm

/-- The trace does not depend on the direction in which the closed curve is run. -/
theorem isTraceAlong_reverse (h : IsTraceAlong π dev γ v) :
    IsTraceAlong π dev (fun t => γ (-t)) v := by
  obtain ⟨M, hM, rfl⟩ := h
  have hM' := HolonomyLiftSanity.isHolonomyLift_reverse π dev γ M hM
  exact ⟨M⁻¹, hM', (HolonomyLiftSanity.isHolonomyLift_trace_reverse π dev γ M M⁻¹ hM hM').symm⟩

/-- The source's value, for every hyperbolic structure: along a closed curve that has a closed
lift to the covering space whose development is a simple closed curve, as a small circle
bounding an embedded disc has, the trace of the lift of the holonomy is `-2`. -/
theorem isTraceAlong_of_simple_lift (κ : ℝ → X) (hκ : Continuous κ) (hπ : ∀ t, π (κ t) = γ t)
    (hper : Function.Periodic κ 1) (hinj : Set.InjOn (fun t => dev (κ t)) (Set.Ico 0 1))
    (h : IsTraceAlong π dev γ v) : v = -2 := by
  obtain ⟨M, hM, rfl⟩ := h
  rw [IsHolonomyLift.eq_neg_one_of_simple_lift hM hκ hπ hper hinj]
  simp

end Curve

/-- A constant curve is closed but not immersed: it has no trace. -/
theorem not_isTraceAlong_const (z : ℍ) (v : ℝ) :
    ¬ IsTraceAlong (id : ℍ → ℍ) (id : ℍ → ℍ) (fun _ => z) v := by
  rintro ⟨M, hM, -⟩
  exact HolonomyLiftSanity.not_isHolonomyLift_const z M hM

/-! ### The metrics of one component -/

section Component

variable {S X F E : Type*} [TopologicalSpace S] [TopologicalSpace X]

/-- The surfaces of the source are connected, and on them the metrics of one component are those of
the surface: the shear coordinates are those of `Teichmuller.IsShearCoordinates`, which only a
connected surface has. -/
theorem isShearCoordinates_iff (lam : Surface.IdealTriangulation S F E) (π : X → S) (dev : X → ℍ)
    (x : E → ℝ) :
    IsShearCoordinates lam π dev x ↔ ConnectedSpace S ∧ IsShearOnComponent lam π dev x := by
  constructor
  · intro h
    exact ⟨ShearSanity.connectedSpace_of_isShearCoordinates lam π dev x h, h.2.2.1, Set.univ,
      isClopen_univ, fun _ => Set.mem_univ _,
      (FurtherNotions.ClassicalTrace.isShearCoordinates_restrictClopen_univ _).2 h⟩
  · rintro ⟨_, -, C, hC, hπ, h⟩
    have := h.1.1
    obtain ⟨a⟩ : Nonempty X := inferInstance
    obtain rfl := hC.eq_univ ⟨π a, hπ a⟩
    exact (FurtherNotions.ClassicalTrace.isShearCoordinates_restrictClopen_univ hπ).1 h

/-- A metric of a connected surface is read as one of its only component. -/
instance {lam : Surface.IdealTriangulation S F E} {π : X → S} {dev : X → ℍ} {x : E → ℝ} :
    Coe (IsShearCoordinates lam π dev x) (IsShearOnComponent lam π dev x) :=
  ⟨fun h => ((isShearCoordinates_iff lam π dev x).1 h).2⟩

/-- Every component of a triangulated surface has metrics, whether the surface is connected or not:
positive numbers on the edges are the shear coordinates of a metric on the component of the point
`s` exactly when they are `1` on the boundary edges in this component. -/
theorem exists_isShearOnComponent_iff {F : Type u} (lam : Surface.IdealTriangulation S F E)
    (x : E → ℝ) (s : S) :
    (∃ (X : Type u) (_ : TopologicalSpace X) (π : X → S) (dev : X → ℍ),
      IsShearOnComponent lam π dev x ∧ s ∈ Set.range π) ↔
      (∀ e, 0 < x e) ∧
        ∀ e, lam.IsBoundaryEdge e → lam.edgeSet e ⊆ connectedComponent s → x e = 1 := by
  have hb {C : Set S} (hC : IsClopen C) (e : {e // lam.edgeSet e ⊆ C}) :
      (lam.restrictClopen hC).IsBoundaryEdge e ↔ lam.IsBoundaryEdge e := by
    have hf (p : F × Fin 3) (h : lam.side p.1 p.2 = e) : lam.faceSet p.1 ⊆ C :=
      (lam.edgeSet_side_subset_iff hC p.1 p.2).1 (h ▸ e.2)
    constructor
    · rintro ⟨⟨f, k⟩, h, hu⟩
      exact ⟨(f, k), congrArg Subtype.val h, fun q hq => Prod.ext
        (congrArg (fun p => p.1.1) (hu (⟨q.1, hf q hq⟩, q.2) (Subtype.ext hq)))
        (congrArg (fun p => p.2) (hu (⟨q.1, hf q hq⟩, q.2) (Subtype.ext hq)))⟩
    · rintro ⟨p, h, hu⟩
      exact ⟨(⟨p.1, hf p h⟩, p.2), Subtype.ext h, fun q hq => Prod.ext
        (Subtype.ext (congrArg (fun p => p.1) (hu (q.1, q.2) (congrArg Subtype.val hq))))
        (congrArg (fun p => p.2) (hu (q.1, q.2) (congrArg Subtype.val hq)))⟩
  constructor
  · rintro ⟨X, _, π, dev, ⟨hx, C, hC, hπ, h⟩, a, rfl⟩
    exact ⟨hx, fun e he hes => h.2.2.2.1
      ⟨e, hes.trans (hC.connectedComponent_subset (hπ a))⟩ ((hb hC _).2 he)⟩
  · rintro ⟨hx, h1⟩
    have hC := lam.isClopen_connectedComponent s
    obtain ⟨X, _, π, dev, h⟩ := (ShearSanity.exists_isShearCoordinates_iff
      (lam.restrictClopen hC) fun e => x e).2 ⟨isConnected_iff_connectedSpace.1
        isConnected_connectedComponent, fun e => hx e, fun e he => h1 e ((hb hC e).1 he) e.2⟩
    obtain ⟨a, ha⟩ := h.1.2.2 ⟨s, mem_connectedComponent⟩
    exact ⟨X, _, fun a => π a, dev, ⟨hx, _, hC, fun a => (π a).2, h⟩, a, congrArg Subtype.val ha⟩

end Component

/-! ### The square cut by a diagonal -/

/-- For every `t > 0` the square cut by a diagonal, developed onto the ideal triangles with
vertices `∞, -1, 0` and `∞, 0, t`, is a hyperbolic structure with the shear coordinates `t` on
the diagonal and `1` on the four sides. -/
theorem isShearCoordinates_squareDev (t : ℝ) (ht : 0 < t) :
    IsShearCoordinates squareTriangulation id (squareDev t ht) ![t, 1, 1, 1, 1] :=
  (ShearSanity.isShearCoordinates_square_iff squareTriangulation rfl (squareDev t ht)
    (continuous_squareDev t ht) (injective_squareDev t ht) t ht (fun _ => rfl) (fun _ => rfl)
    _).2 ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The loop of the square, which is developed onto a hyperbolic circle for every `t > 0`, has
the trace `-2` for all these structures. -/
theorem isTraceAlong_squareLoop (t : ℝ) (ht : 0 < t) (v : ℝ) :
    IsTraceAlong id (squareDev t ht) squareLoop v ↔ v = -2 := by
  have h := isHolonomyLift_squareLoop t ht
  constructor
  · rintro ⟨M, hM, rfl⟩
    rw [HolonomyLiftSanity.isHolonomyLift_trace_eq _ _ _ _ M h hM]
    simp
  · rintro rfl
    exact ⟨-1, h, by simp⟩

/-- The constant polynomial `-2` expresses the trace along the loop of the square, for every
one of these structures. -/
theorem isTraceExpression_squareLoop (t : ℝ) (ht : 0 < t) :
    IsTraceExpression squareTriangulation id (squareDev t ht) squareLoop (-2) := by
  intro x v _ hv
  have e : (-2 : Skein.ChekhovFock ℂ 1 squareTriangulation.side) = -(1 + 1) := by
    rw [one_add_one_eq_two]
  rw [(isTraceAlong_squareLoop t ht v).1 hv, e, map_neg, map_add,
    ShearEvaluationSanity.shearEval_one]
  norm_num

/-- A closed curve without a trace, such as a curve that is not immersed, imposes no condition:
every polynomial expresses the trace along it. -/
theorem isTraceExpression_of_not_isTraceAlong {S X F E : Type*} [TopologicalSpace S]
    [TopologicalSpace X] [Fintype F] [Fintype E] (lam : Surface.IdealTriangulation S F E)
    (π : X → S) (dev : X → ℍ) (γ : ℝ → S) (h : ∀ v, ¬ IsTraceAlong π dev γ v)
    (P : Skein.ChekhovFock ℂ 1 lam.side) : IsTraceExpression lam π dev γ P :=
  fun _ v _ hv => (h v hv).elim

/-- The square with `t = 1` pushed up by `i`: the developing map of the square followed by the
map `z ↦ z + i`, which is not an isometry of the hyperbolic plane.  The two faces go to the
ideal triangles with vertices `∞, -1, 0` and `∞, 0, 1` pushed up by `i`, which stay away from
the real line. -/
noncomputable def raisedSquareDev (s : Surface.IdealRealization squareSide) : ℍ :=
  ⟨(squareDev 1 one_pos s : ℂ) + Complex.I,
    by simpa using add_pos (squareDev 1 one_pos s).im_pos one_pos⟩

/-- A structure without shear coordinates imposes no condition.  The square pushed up by `i` is
developed by a continuous injective map, so that it carries a hyperbolic structure; but its
faces are not developed onto ideal triangles, so it has no shear coordinates, whatever the
numbers, and every polynomial expresses the trace along every curve for it.  The constant `2`
does so along the loop of the square, although a trace along this loop can only be `-2`, the
developed loop being a simple closed curve. -/
theorem isTraceExpression_raisedSquareDev :
    IsDevelopment id raisedSquareDev ∧
      (∀ x, ¬ IsShearCoordinates squareTriangulation id raisedSquareDev x) ∧
      (∀ v, IsTraceAlong id raisedSquareDev squareLoop v → v = -2) ∧
      ∀ γ P, IsTraceExpression squareTriangulation id raisedSquareDev γ P := by
  have hc : Continuous raisedSquareDev :=
    UpperHalfPlane.isEmbedding_coe.continuous_iff.2
      ((UpperHalfPlane.continuous_coe.comp (continuous_squareDev 1 one_pos)).add continuous_const)
  have hinj : Function.Injective raisedSquareDev := by
    intro s s' h
    have h2 : (raisedSquareDev s : ℂ) = raisedSquareDev s' := congrArg _ h
    exact injective_squareDev 1 one_pos (UpperHalfPlane.ext (add_right_cancel h2))
  have hno : ∀ x, ¬ IsShearCoordinates squareTriangulation id raisedSquareDev x :=
    ShearSanity.not_isShearCoordinates_shift squareTriangulation raisedSquareDev 0 fun _ => rfl
  have hS := ShearSanity.connectedSpace_of_isShearCoordinates _ _ _ _
    (isShearCoordinates_squareDev 1 one_pos)
  refine ⟨isDevelopment_id_of_injective hc hinj, hno, fun v hv => ?_,
    fun γ P x _ hx _ => (hno x ((isShearCoordinates_iff _ _ _ _).2 ⟨hS, hx⟩)).elim⟩
  refine isTraceAlong_of_simple_lift squareLoop contMDiff_squareLoop.continuous (fun _ => rfl)
    periodic_squareLoop (fun u hu u' hu' h => ?_) hv
  obtain ⟨n, hn⟩ := exists_int_of_squareLoop_eq (hinj h)
  have h1 : (-1 : ℝ) < n := by linarith [hu.1, hu.2, hu'.1, hu'.2]
  have h2 : (n : ℝ) < 1 := by linarith [hu.1, hu.2, hu'.1, hu'.2]
  have h0 : n = 0 := by
    have h1' : (-1 : ℤ) < n := by exact_mod_cast h1
    have h2' : n < (1 : ℤ) := by exact_mod_cast h2
    omega
  rw [hn, h0]
  simp

/-! ### The annulus cut into two triangles -/

/-- The core loop of the annulus cut into two triangles, for the structure with the parameters
`ℓ > 0` and `β`, whose holonomy along the loop is the dilation `z ↦ exp ℓ * z`, has the trace
`exp (ℓ / 2) + exp (-(ℓ / 2))`: the trace depends on the structure. -/
theorem isTraceAlong_annulusLoop (ℓ : ℝ) (hℓ : 0 < ℓ) (β v : ℝ) :
    IsTraceAlong annulusProj (annulusDev ℓ β) annulusLoop v ↔
      v = Real.exp (ℓ / 2) + Real.exp (-(ℓ / 2)) := by
  have h := isHolonomyLift_annulusLoop hℓ β
  constructor
  · rintro ⟨M, hM, rfl⟩
    rw [HolonomyLiftSanity.isHolonomyLift_trace_eq _ _ _ _ M h hM,
      HolonomyLiftSanity.trace_dil]
  · rintro rfl
    exact ⟨_, h, (HolonomyLiftSanity.trace_dil _).symm⟩

/-- The value of the polynomial `Z₀ Z₁ + Z₀⁻¹ Z₁ + Z₀⁻¹ Z₁⁻¹`, where `Z₀` and `Z₁` are the
generators of the two interior edges of the annulus, at the numbers `a ^ 2` and `b ^ 2` on these
edges. -/
theorem shearEval_annulus_stateSum {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    shearEval 1 annulusTriangulation.side ![a ^ 2, b ^ 2, 1, 1]
        (Skein.ChekhovFock.monomial 1 _ ![1, 1, 0, 0] +
          Skein.ChekhovFock.monomial 1 _ ![-1, 1, 0, 0] +
          Skein.ChekhovFock.monomial 1 _ ![-1, -1, 0, 0]) =
      ((a * b + a⁻¹ * b + a⁻¹ * b⁻¹ : ℝ) : ℂ) := by
  rw [map_add, map_add, shearEval_annulus_monomial ha hb, shearEval_annulus_monomial ha hb,
    shearEval_annulus_monomial ha hb]
  push_cast
  simp [zpow_neg]

/-- The shear coordinates of the annulus with the parameters `ℓ > 0` and `β` are the squares of
the numbers `s (1 + c ^ 2) / (c (s ^ 2 - 1))` and `c (s ^ 2 - 1) / (s ^ 2 + c ^ 2)`, where
`s = exp (ℓ / 2)` and `c = exp (β / 2)`. -/
theorem annulus_coordinates_eq (ℓ : ℝ) (hℓ : 0 < ℓ) (β : ℝ) :
    (![Real.exp ℓ * (1 + Real.exp β) ^ 2 / (Real.exp β * (Real.exp ℓ - 1) ^ 2),
        Real.exp β * (Real.exp ℓ - 1) ^ 2 / (Real.exp ℓ + Real.exp β) ^ 2, 1, 1] : Fin 4 → ℝ) =
      ![(Real.exp (ℓ / 2) * (1 + Real.exp (β / 2) ^ 2) /
          (Real.exp (β / 2) * (Real.exp (ℓ / 2) ^ 2 - 1))) ^ 2,
        (Real.exp (β / 2) * (Real.exp (ℓ / 2) ^ 2 - 1) /
          (Real.exp (ℓ / 2) ^ 2 + Real.exp (β / 2) ^ 2)) ^ 2, 1, 1] := by
  have hs : 1 < Real.exp (ℓ / 2) := Real.one_lt_exp_iff.2 (by linarith)
  have hc : 0 < Real.exp (β / 2) := Real.exp_pos _
  have hL : Real.exp ℓ = Real.exp (ℓ / 2) ^ 2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have hB : Real.exp β = Real.exp (β / 2) ^ 2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [hL, hB]
  set s := Real.exp (ℓ / 2)
  set c := Real.exp (β / 2)
  have h1 : s ^ 2 - 1 ≠ 0 := by nlinarith
  have h2 : s ^ 2 + c ^ 2 ≠ 0 := by positivity
  congr 1
  · field_simp
  · congr 1
    field_simp

/-- A case of Lemma 4 of the source.  For all `ℓ > 0` and `β` the annulus cut into two
triangles has a hyperbolic structure, on its universal covering space, whose holonomy
along the core loop is the dilation `z ↦ exp ℓ * z`.  The core loop meets the interior edge `1`
at the time `0` and the interior edge `0` at the time `1 / 2`, and a knot with vertical framing
lies over it.  The shear coordinates of the structure are `L (1 + B) ^ 2 / (B (L - 1) ^ 2)` and
`B (L - 1) ^ 2 / (L + B) ^ 2` on the two interior edges `0` and `1`, where `L = exp ℓ` and
`B = exp β`, and `1` on the two boundary edges; the trace along the core loop is
`exp (ℓ / 2) + exp (-(ℓ / 2))`; and the polynomial `Z₀ Z₁ + Z₀⁻¹ Z₁ + Z₀⁻¹ Z₁⁻¹` in the
generators of the two interior edges expresses this trace, for all these structures.

This polynomial is the state sum of Lemma 4 for a closed curve that crosses the two edges once
each, turning to the right after the edge `0` and to the left after the edge `1`: of the four
states, three have the coefficient `1` and one the coefficient `0`.  That the core loop turns
in this way is read off the picture of the annulus; it is not part of the statement. -/
theorem isTraceExpression_annulusLoop (ℓ : ℝ) (hℓ : 0 < ℓ) (β : ℝ) :
    (annulusLoop 0 ∈ annulusTriangulation.edgeSet 1 ∧
        annulusLoop (1 / 2) ∈ annulusTriangulation.edgeSet 0) ∧
      Skein.StatedSurfaceTangle.IsVerticalKnot (annulusKnot ℤˣ) annulusLoop ∧
      IsShearCoordinates annulusTriangulation annulusProj (annulusDev ℓ β)
        ![Real.exp ℓ * (1 + Real.exp β) ^ 2 / (Real.exp β * (Real.exp ℓ - 1) ^ 2),
          Real.exp β * (Real.exp ℓ - 1) ^ 2 / (Real.exp ℓ + Real.exp β) ^ 2, 1, 1] ∧
      IsTraceAlong annulusProj (annulusDev ℓ β) annulusLoop
        (Real.exp (ℓ / 2) + Real.exp (-(ℓ / 2))) ∧
      IsTraceExpression annulusTriangulation annulusProj (annulusDev ℓ β) annulusLoop
        (Skein.ChekhovFock.monomial 1 _ ![1, 1, 0, 0] +
          Skein.ChekhovFock.monomial 1 _ ![-1, 1, 0, 0] +
          Skein.ChekhovFock.monomial 1 _ ![-1, -1, 0, 0]) := by
  refine ⟨⟨annulusLoop_mem_edgeSet.2, annulusLoop_mem_edgeSet.1⟩, isVerticalKnot_annulusKnot ℤˣ,
    isShearCoordinates_annulusDev hℓ β, (isTraceAlong_annulusLoop ℓ hℓ β _).2 rfl, ?_⟩
  intro x v hx hv
  have h := isShearCoordinates_annulusDev hℓ β
  have hS := ((isShearCoordinates_iff _ _ _ _).1 h).1
  rw [ShearSanity.isShearCoordinates_unique _ _ _ _ _
      ((isShearCoordinates_iff _ _ _ _).2 ⟨hS, hx⟩) h,
    (isTraceAlong_annulusLoop ℓ hℓ β v).1 hv, annulus_coordinates_eq ℓ hℓ β]
  have hs : 1 < Real.exp (ℓ / 2) := Real.one_lt_exp_iff.2 (by linarith)
  have hc : 0 < Real.exp (β / 2) := Real.exp_pos _
  rw [Real.exp_neg]
  set s := Real.exp (ℓ / 2)
  set c := Real.exp (β / 2)
  have h1 : 0 < s ^ 2 - 1 := by nlinarith
  rw [shearEval_annulus_stateSum (by positivity) (by positivity)]
  congr 1
  field_simp
  ring

/-- These structures fill the plane of the shear coordinates of the annulus, and the trace along
the core loop is a function of the coordinates: for all `a, b > 0` one of them has the shear
coordinates `a ^ 2` and `b ^ 2` on the two interior edges, and its trace along the core loop is
`a b + a⁻¹ b + a⁻¹ b⁻¹`, the value of the polynomial of Lemma 4. -/
theorem exists_isTraceAlong_annulusLoop {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ ℓ β : ℝ,
      IsShearCoordinates annulusTriangulation annulusProj (annulusDev ℓ β)
        ![a ^ 2, b ^ 2, 1, 1] ∧
      IsTraceAlong annulusProj (annulusDev ℓ β) annulusLoop (a * b + a⁻¹ * b + a⁻¹ * b⁻¹) := by
  obtain ⟨ℓ, β, hℓ, hv, hx⟩ := exists_isShearCoordinates_annulusDev ha hb
  exact ⟨ℓ, β, hx, (isTraceAlong_annulusLoop ℓ hℓ β _).2 hv.symm⟩

/-- The number `log 4 / 2` is the logarithm of `2`. -/
theorem exp_log_four_half : Real.exp (Real.log 4 / 2) = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  norm_num [Real.exp_log]

/-- A polynomial that expresses the trace along the core loop of the annulus for the structure
with the parameters `ℓ = log 4` and `β = 0`, whose holonomy is `z ↦ 4 z` and whose shear
coordinates are `16 / 9`, `9 / 25`, `1`, `1`, has the value `5 / 2` there. -/
theorem eval_of_isTraceExpression_annulusLoop
    (P : Skein.ChekhovFock ℂ 1 annulusTriangulation.side)
    (h : IsTraceExpression annulusTriangulation annulusProj (annulusDev (Real.log 4) 0)
      annulusLoop P) :
    shearEval 1 annulusTriangulation.side ![(4 / 3) ^ 2, (3 / 5) ^ 2, 1, 1] P = 5 / 2 := by
  have hℓ : (0 : ℝ) < Real.log 4 := Real.log_pos (by norm_num)
  have h2 := h _ _ ((isShearCoordinates_iff _ _ _ _).1 (isShearCoordinates_annulusDev hℓ 0)).2
    ((isTraceAlong_annulusLoop _ hℓ 0 _).2 rfl)
  rw [Real.exp_neg, exp_log_four_half, Real.exp_log (by norm_num), Real.exp_zero] at h2
  norm_num at h2
  rw [← h2]
  congr 3 <;> norm_num

/-- The state sum for the two turns exchanged, `Z₀ Z₁ + Z₀ Z₁⁻¹ + Z₀⁻¹ Z₁⁻¹`, does not express
the trace along the core loop of the annulus: at the shear coordinates `16 / 9`, `9 / 25` of the
structure with the parameters `log 4` and `0` its value is `769 / 180`, and the trace is
`5 / 2`.  This is also the value of the polynomial `Z₀ Z₁ + Z₀⁻¹ Z₁ + Z₀⁻¹ Z₁⁻¹` at the inverses
of the shear coordinates. -/
theorem not_isTraceExpression_annulusLoop_exchanged :
    ¬ IsTraceExpression annulusTriangulation annulusProj (annulusDev (Real.log 4) 0) annulusLoop
      (Skein.ChekhovFock.monomial 1 _ ![1, 1, 0, 0] +
        Skein.ChekhovFock.monomial 1 _ ![1, -1, 0, 0] +
        Skein.ChekhovFock.monomial 1 _ ![-1, -1, 0, 0]) := by
  intro h
  have h2 := eval_of_isTraceExpression_annulusLoop _ h
  rw [map_add, map_add, shearEval_annulus_monomial (by norm_num) (by norm_num),
    shearEval_annulus_monomial (by norm_num) (by norm_num),
    shearEval_annulus_monomial (by norm_num) (by norm_num)] at h2
  norm_num at h2

/-- The polynomial of Lemma 4 in the shear coordinates themselves instead of their square roots,
`Z₀² Z₁² + Z₀⁻² Z₁² + Z₀⁻² Z₁⁻²`, does not express the trace along the core loop of the annulus:
at the shear coordinates `16 / 9`, `9 / 25` its value is `481 / 200`, and the trace is
`5 / 2`. -/
theorem not_isTraceExpression_annulusLoop_sq :
    ¬ IsTraceExpression annulusTriangulation annulusProj (annulusDev (Real.log 4) 0) annulusLoop
      (Skein.ChekhovFock.monomial 1 _ ![2, 2, 0, 0] +
        Skein.ChekhovFock.monomial 1 _ ![-2, 2, 0, 0] +
        Skein.ChekhovFock.monomial 1 _ ![-2, -2, 0, 0]) := by
  intro h
  have h2 := eval_of_isTraceExpression_annulusLoop _ h
  rw [map_add, map_add, shearEval_annulus_monomial (by norm_num) (by norm_num),
    shearEval_annulus_monomial (by norm_num) (by norm_num),
    shearEval_annulus_monomial (by norm_num) (by norm_num)] at h2
  norm_num at h2

/-! ### The polynomial of a knot -/

/-- The value on the square: a polynomial that expresses the trace along the knot over the loop
of the square takes the value `-2` at the shear coordinates `t, 1, 1, 1, 1`, for every
`t > 0`. -/
theorem isTracePolynomial_squareKnot (P : Skein.ChekhovFock ℂ 1 squareTriangulation.side)
    (h : IsTracePolynomial squareTriangulation (squareKnot ℤˣ) P) (t : ℝ) (ht : 0 < t) :
    shearEval 1 squareTriangulation.side ![t, 1, 1, 1, 1] P = -2 := by
  have h2 := h _ id (squareDev t ht) squareLoop (isVerticalKnot_squareKnot ℤˣ) ![t, 1, 1, 1, 1] (-2)
    (isShearCoordinates_squareDev t ht) ((isTraceAlong_squareLoop t ht (-2)).2 rfl)
  rw [h2]
  norm_num

/-- The constant polynomial `2` does not express the trace along the knot over the loop of the
square: the sign of the trace matters. -/
theorem not_isTracePolynomial_squareKnot_two :
    ¬ IsTracePolynomial squareTriangulation (squareKnot ℤˣ) 2 := by
  intro h
  have h2 := isTracePolynomial_squareKnot _ h 1 one_pos
  have e : (2 : Skein.ChekhovFock ℂ 1 squareTriangulation.side) = (2 : ℂ) • 1 := by
    rw [two_smul, one_add_one_eq_two]
  rw [e, map_smul, ShearEvaluationSanity.shearEval_one] at h2
  norm_num at h2

/-- The polynomial `-2 Z₀²`, where `Z₀` is the generator of the diagonal, has the value `-2` at
the structure with `t = 1` but not at the others: it does not express the trace along the knot
over the loop of the square.  The condition is asked of all structures. -/
theorem not_isTracePolynomial_squareKnot_monomial :
    ¬ IsTracePolynomial squareTriangulation (squareKnot ℤˣ)
      ((-2 : ℂ) • Skein.ChekhovFock.monomial 1 squareTriangulation.side (2 • Pi.single 0 1)) := by
  intro h
  have h2 := isTracePolynomial_squareKnot _ h 2 two_pos
  rw [map_smul, ShearEvaluationSanity.shearEval_gen_sq _ _ _ _ (by simp)] at h2
  norm_num at h2

/-- **The polynomials of the knot of the square.**  A polynomial expresses the trace along the
knot over the loop of the square exactly when its value is `-2` at the shear coordinates
`t, 1, 1, 1, 1`, for every `t > 0`.  Every hyperbolic structure on the square that has shear
coordinates has coordinates of this form, on any universal covering space; every closed curve
under the knot has a simple closed lift in a lifted face, which the developing map sends
injectively onto an ideal triangle of the hyperbolic plane; and the tangent of a simple closed
curve makes one full turn, so the trace of the lifted holonomy is `-2`. -/
theorem isTracePolynomial_squareKnot_iff (P : Skein.ChekhovFock ℂ 1 squareTriangulation.side) :
    IsTracePolynomial squareTriangulation (squareKnot ℤˣ) P ↔
      ∀ t : ℝ, 0 < t → shearEval 1 squareTriangulation.side ![t, 1, 1, 1, 1] P = -2 := by
  refine ⟨fun h t ht => isTracePolynomial_squareKnot P h t ht, ?_⟩
  intro h X _ π dev γ hK x v hx hv
  replace hx := (isShearCoordinates_iff _ _ _ _).2 ⟨((isShearCoordinates_iff _ _ _ _).1
    (isShearCoordinates_squareDev 1 one_pos)).1, hx⟩
  obtain ⟨M, hM, rfl⟩ := hv
  rw [IsHolonomyLift.eq_neg_one_of_squareKnot hK hx hM]
  have hb : ∀ e : Fin 5, e ≠ 0 → squareTriangulation.IsBoundaryEdge e := by
    have key : ∀ e : Fin 5, e ≠ 0 → ∃ p : Fin 2 × Fin 3, squareSide p.1 p.2 = e ∧
        ∀ q : Fin 2 × Fin 3, squareSide q.1 q.2 = e → q = p := by
      decide
    intro e he
    obtain ⟨p, hp, hq⟩ := key e he
    exact ⟨p, hp, hq⟩
  have ex : x = ![x 0, 1, 1, 1, 1] := by
    funext e
    fin_cases e
    · rfl
    · exact hx.2.2.2.1 1 (hb 1 (by decide))
    · exact hx.2.2.2.1 2 (hb 2 (by decide))
    · exact hx.2.2.2.1 3 (hb 3 (by decide))
    · exact hx.2.2.2.1 4 (hb 4 (by decide))
  rw [ex, h (x 0) (hx.2.2.1 0)]
  simp

/-- **A real instance: the knot of the square.**  The constant polynomial `-2` expresses the
trace of the holonomy along the knot over the loop of the square, for all hyperbolic structures
with shear coordinates and all closed curves under the knot.  So the condition asked of the
image of a knot can be met, sign included. -/
theorem isTracePolynomial_squareKnot_neg_two :
    IsTracePolynomial squareTriangulation (squareKnot ℤˣ) (-2) := by
  refine (isTracePolynomial_squareKnot_iff _).2 fun t _ => ?_
  have e : (-2 : Skein.ChekhovFock ℂ 1 squareTriangulation.side) = -(1 + 1) := by
    rw [one_add_one_eq_two]
  rw [e, map_neg, map_add, ShearEvaluationSanity.shearEval_one]
  norm_num

/-- The value on the annulus: a polynomial that expresses the trace along the knot over the core
loop of the annulus has, at the numbers `a ^ 2` and `b ^ 2` on the two interior edges and `1` on
the two boundary edges, the value `a b + a⁻¹ b + a⁻¹ b⁻¹` of the polynomial of Lemma 4, for all
`a, b > 0`.  So its values at all the shear coordinates of the annulus are determined. -/
theorem isTracePolynomial_annulusKnot (P : Skein.ChekhovFock ℂ 1 annulusTriangulation.side)
    (h : IsTracePolynomial annulusTriangulation (annulusKnot ℤˣ) P) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) :
    shearEval 1 annulusTriangulation.side ![a ^ 2, b ^ 2, 1, 1] P =
      ((a * b + a⁻¹ * b + a⁻¹ * b⁻¹ : ℝ) : ℂ) := by
  obtain ⟨ℓ, β, hx, hv⟩ := exists_isTraceAlong_annulusLoop ha hb
  exact h _ annulusProj (annulusDev ℓ β) annulusLoop (isVerticalKnot_annulusKnot ℤˣ) _ _ hx hv

/-- The polynomial of a knot is determined.  Among the combinations of the monomials
`Z₀ ^ m Z₁ ^ n` in the generators of the two interior edges of the annulus, the only one that can
express the trace along the knot over the core loop is the polynomial
`Z₀ Z₁ + Z₀⁻¹ Z₁ + Z₀⁻¹ Z₁⁻¹` of Lemma 4.  The generators of the two boundary edges are left out:
the shear coordinates are `1` along the boundary edges, so the traces do not see them. -/
theorem eq_of_isTracePolynomial_annulusKnot
    (P : Skein.ChekhovFock ℂ 1 annulusTriangulation.side)
    (hP : P ∈ Submodule.span ℂ (Set.range fun m : ℤ × ℤ =>
      Skein.ChekhovFock.monomial (1 : ℂˣ) annulusTriangulation.side ![m.1, m.2, 0, 0]))
    (h : IsTracePolynomial annulusTriangulation (annulusKnot ℤˣ) P) :
    P = Skein.ChekhovFock.monomial 1 _ ![1, 1, 0, 0] +
      Skein.ChekhovFock.monomial 1 _ ![-1, 1, 0, 0] +
      Skein.ChekhovFock.monomial 1 _ ![-1, -1, 0, 0] := by
  have hsub : Submodule.span ℂ (Set.range fun m : ℤ × ℤ =>
      Skein.ChekhovFock.monomial (1 : ℂˣ) annulusTriangulation.side ![m.1, m.2, 0, 0]) ≤
      Submodule.span ℂ {M | ∃ k : Fin 4 → ℤ, (∀ i ∈ ({2, 3} : Set (Fin 4)), k i = 0) ∧
        Skein.ChekhovFock.monomial (1 : ℂˣ) annulusTriangulation.side k = M} := by
    refine Submodule.span_mono ?_
    rintro _ ⟨m, rfl⟩
    refine ⟨_, fun i hi => ?_, rfl⟩
    rcases hi with rfl | rfl <;> rfl
  have hmem : ∀ m n : ℤ,
      Skein.ChekhovFock.monomial (1 : ℂˣ) annulusTriangulation.side ![m, n, 0, 0] ∈
      Submodule.span ℂ (Set.range fun m : ℤ × ℤ =>
        Skein.ChekhovFock.monomial (1 : ℂˣ) annulusTriangulation.side ![m.1, m.2, 0, 0]) :=
    fun m n => Submodule.subset_span ⟨(m, n), rfl⟩
  refine eq_of_forall_shearEval_eq_of_mem_span 1 annulusTriangulation.side {2, 3} _ _ (hsub hP)
    (hsub (Submodule.add_mem _ (Submodule.add_mem _ (hmem 1 1) (hmem (-1) 1)) (hmem (-1) (-1))))
    fun x hx hx1 => ?_
  have e : x = ![Real.sqrt (x 0) ^ 2, Real.sqrt (x 1) ^ 2, 1, 1] := by
    funext i
    fin_cases i
    · exact (Real.sq_sqrt (hx 0).le).symm
    · exact (Real.sq_sqrt (hx 1).le).symm
    · exact hx1 2 (Or.inl rfl)
    · exact hx1 3 (Or.inr rfl)
  rw [e, isTracePolynomial_annulusKnot P h (Real.sqrt_pos.2 (hx 0)) (Real.sqrt_pos.2 (hx 1)),
    shearEval_annulus_stateSum (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]

/-- No constant expresses the trace along the knot over the core loop of the annulus: the trace
is `3` for the structure with the shear coordinates `1`, `1` and `9 / 2` for the structure with
the shear coordinates `1`, `4`. -/
theorem not_isTracePolynomial_annulusKnot_const (c : ℂ) :
    ¬ IsTracePolynomial annulusTriangulation (annulusKnot ℤˣ) (c • 1) := by
  intro h
  have h1 := isTracePolynomial_annulusKnot _ h (a := 1) (b := 1) one_pos one_pos
  have h2 := isTracePolynomial_annulusKnot _ h (a := 1) (b := 2) one_pos two_pos
  rw [map_smul, ShearEvaluationSanity.shearEval_one] at h1 h2
  rw [h1] at h2
  norm_num at h2

/-- The state sum for the two turns exchanged, `Z₀ Z₁ + Z₀ Z₁⁻¹ + Z₀⁻¹ Z₁⁻¹`, does not express
the trace along the knot over the core loop of the annulus. -/
theorem not_isTracePolynomial_annulusKnot_exchanged :
    ¬ IsTracePolynomial annulusTriangulation (annulusKnot ℤˣ)
      (Skein.ChekhovFock.monomial 1 _ ![1, 1, 0, 0] +
        Skein.ChekhovFock.monomial 1 _ ![1, -1, 0, 0] +
        Skein.ChekhovFock.monomial 1 _ ![-1, -1, 0, 0]) := by
  intro h
  have h2 := isTracePolynomial_annulusKnot _ h (a := 1) (b := 2) one_pos two_pos
  rw [map_add, map_add, shearEval_annulus_monomial (by norm_num) (by norm_num),
    shearEval_annulus_monomial (by norm_num) (by norm_num),
    shearEval_annulus_monomial (by norm_num) (by norm_num)] at h2
  norm_num at h2

section General

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} [Fintype F] [Fintype E]

/-- A stated tangle that is not a knot with vertical framing imposes no condition: every
polynomial expresses the trace along it. -/
theorem isTracePolynomial_of_not_isVerticalKnot (lam : Surface.IdealTriangulation S F E)
    (K : Skein.StatedSurfaceTangle (𝓡∂ 2) S) (h : ∀ γ, ¬ K.IsVerticalKnot γ)
    (P : Skein.ChekhovFock ℂ 1 lam.side) : IsTracePolynomial lam K P :=
  fun _ _ _ _ γ hK => (h γ hK).elim

/-! ### The homomorphism -/

variable [BoundarylessManifold (𝓡∂ 2) S]

/-- The complete metrics: for a hyperbolic metric given by a uniformisation `p` with Fuchsian
group `Δ`, with the identity of the upper half-plane as developing map, a classical trace
computes the trace of the canonical lift of the holonomy along the projection of a knot.  This
is the statement of the introduction of the source. -/
theorem eval_of_isUniformization (o : Manifold.Orientation (𝓡∂ 2) S)
    (lam : Surface.IdealTriangulation S F E)
    (τ : (Skein.CoarseStatedSkein o ℂ ((1 : ℂˣ)⁻¹ ^ 2))ᵐᵒᵖ →ₐ[ℂ]
      ↥(Skein.ChekhovFock.balanced (1 : ℂˣ) lam.side))
    (hτ : IsClassicalTrace o lam τ) :
    ∀ (Δ : Subgroup SL(2, ℝ)) (p : ℍ → S), IsUniformization Δ p →
      ∀ x : E → ℝ, IsShearCoordinates lam p id x →
        ∀ (K : Skein.StatedSurfaceTangle (𝓡∂ 2) S) (γ : ℝ → S) (M : SL(2, ℝ)),
          K.IsVerticalKnot γ → IsHolonomyLift p id γ M →
            shearEval 1 lam.side x
                (τ (op (Skein.CoarseStatedSkein.mk o ℂ _ K)) : Skein.ChekhovFock ℂ 1 lam.side) =
              ((Matrix.trace (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ) : ℂ) := by
  intro Δ p _ x hx K γ M hK hM
  exact hτ K (ULift.{u} ℍ) (p ∘ Homeomorph.ulift) (id ∘ Homeomorph.ulift) γ hK x _
    (hx.comp_homeomorph Homeomorph.ulift) ⟨M, hM.comp_homeomorph Homeomorph.ulift, rfl⟩

/-- Two classical traces send a knot to polynomials with the same value at every hyperbolic
structure: the classical trace is determined, on knots with immersed projection, as a function
of the structure. -/
theorem eval_eq (o : Manifold.Orientation (𝓡∂ 2) S)
    (lam : Surface.IdealTriangulation S F E)
    (τ τ' : (Skein.CoarseStatedSkein o ℂ ((1 : ℂˣ)⁻¹ ^ 2))ᵐᵒᵖ →ₐ[ℂ]
      ↥(Skein.ChekhovFock.balanced (1 : ℂˣ) lam.side))
    (hτ : IsClassicalTrace o lam τ) (hτ' : IsClassicalTrace o lam τ')
    (X : Type u) [TopologicalSpace X] (π : X → S) (dev : X → ℍ) (x : E → ℝ)
    (hx : IsShearOnComponent lam π dev x)
    (K : Skein.StatedSurfaceTangle (𝓡∂ 2) S) (γ : ℝ → S) (v : ℝ)
    (hK : K.IsVerticalKnot γ) (hv : IsTraceAlong π dev γ v) :
    shearEval 1 lam.side x
        (τ (op (Skein.CoarseStatedSkein.mk o ℂ _ K)) : Skein.ChekhovFock ℂ 1 lam.side) =
      shearEval 1 lam.side x
        (τ' (op (Skein.CoarseStatedSkein.mk o ℂ _ K)) : Skein.ChekhovFock ℂ 1 lam.side) := by
  rw [hτ K X π dev γ hK x v hx hv, hτ' K X π dev γ hK x v hx hv]

/-- The classical trace is multiplicative: the value, at the shear coordinates of a structure,
of the image of the product of the classes of two knots is the product of the traces along
their projections. -/
theorem eval_mul (o : Manifold.Orientation (𝓡∂ 2) S)
    (lam : Surface.IdealTriangulation S F E)
    (τ : (Skein.CoarseStatedSkein o ℂ ((1 : ℂˣ)⁻¹ ^ 2))ᵐᵒᵖ →ₐ[ℂ]
      ↥(Skein.ChekhovFock.balanced (1 : ℂˣ) lam.side))
    (hτ : IsClassicalTrace o lam τ)
    (X : Type u) [TopologicalSpace X] (π : X → S) (dev : X → ℍ) (x : E → ℝ)
    (hx : IsShearOnComponent lam π dev x)
    (K K' : Skein.StatedSurfaceTangle (𝓡∂ 2) S) (γ γ' : ℝ → S) (v v' : ℝ)
    (hK : K.IsVerticalKnot γ) (hK' : K'.IsVerticalKnot γ')
    (hv : IsTraceAlong π dev γ v) (hv' : IsTraceAlong π dev γ' v') :
    shearEval 1 lam.side x
        (τ (op (Skein.CoarseStatedSkein.mk o ℂ _ K) * op (Skein.CoarseStatedSkein.mk o ℂ _ K')) :
          Skein.ChekhovFock ℂ 1 lam.side) = ((v * v' : ℝ) : ℂ) := by
  rw [map_mul, Subalgebra.coe_mul, ShearEvaluationSanity.shearEval_mul lam.side x hx.1,
    hτ K X π dev γ hK x v hx hv, hτ K' X π dev γ' hK' x v' hx hv']
  push_cast
  rfl

/-- A homomorphism whose value on a knot, at the shear coordinates of some hyperbolic structure,
is not the trace along the projection of the knot is not a classical trace. -/
theorem not_isClassicalTrace_of_eval_ne (o : Manifold.Orientation (𝓡∂ 2) S)
    (lam : Surface.IdealTriangulation S F E)
    (τ : (Skein.CoarseStatedSkein o ℂ ((1 : ℂˣ)⁻¹ ^ 2))ᵐᵒᵖ →ₐ[ℂ]
      ↥(Skein.ChekhovFock.balanced (1 : ℂˣ) lam.side))
    (X : Type u) [TopologicalSpace X] (π : X → S) (dev : X → ℍ) (x : E → ℝ)
    (hx : IsShearOnComponent lam π dev x)
    (K : Skein.StatedSurfaceTangle (𝓡∂ 2) S) (γ : ℝ → S) (v : ℝ)
    (hK : K.IsVerticalKnot γ) (hv : IsTraceAlong π dev γ v)
    (h : shearEval 1 lam.side x
        (τ (op (Skein.CoarseStatedSkein.mk o ℂ _ K)) : Skein.ChekhovFock ℂ 1 lam.side) ≠ (v : ℂ)) :
    ¬ IsClassicalTrace o lam τ :=
  fun hτ => h (hτ K X π dev γ hK x v hx hv)

/-- On a surface that is not connected the metrics of every component count.  For two disjoint
surfaces with ideal triangulations, a classical trace sends a knot over the closed curve `γ` of the
first one to a polynomial whose value is the trace along `γ`, at the shear coordinates of any metric
of the first surface and any positive numbers on the edges of the second one. -/
theorem eval_sum {S' : Type u} [TopologicalSpace S'] [ChartedSpace (EuclideanHalfSpace 2) S']
    [IsManifold (𝓡∂ 2) ∞ S'] [BoundarylessManifold (𝓡∂ 2) S'] {F' E' : Type*} [Fintype F']
    [Fintype E'] (o : Manifold.Orientation (𝓡∂ 2) (S ⊕ S'))
    (lam : Surface.IdealTriangulation S F E) (lam' : Surface.IdealTriangulation S' F' E')
    (τ : (Skein.CoarseStatedSkein o ℂ ((1 : ℂˣ)⁻¹ ^ 2))ᵐᵒᵖ →ₐ[ℂ]
      ↥(Skein.ChekhovFock.balanced (1 : ℂˣ) (lam.sum lam').side))
    (hτ : IsClassicalTrace o (lam.sum lam') τ)
    (X : Type u) [TopologicalSpace X] (π : X → S) (dev : X → ℍ) (x : E → ℝ) (x' : E' → ℝ)
    (hx : IsShearCoordinates lam π dev x) (hx' : ∀ e, 0 < x' e)
    (K : Skein.StatedSurfaceTangle (𝓡∂ 2) (S ⊕ S')) (γ : ℝ → S) (M : SL(2, ℝ))
    (hK : K.IsVerticalKnot (Sum.inl ∘ γ)) (hM : IsHolonomyLift π dev γ M) :
    shearEval 1 (lam.sum lam').side (Sum.elim x x')
        (τ (op (Skein.CoarseStatedSkein.mk o ℂ _ K)) :
          Skein.ChekhovFock ℂ 1 (lam.sum lam').side) =
      ((Matrix.trace (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ) : ℂ) :=
  hτ K X (Sum.inl ∘ π) dev (Sum.inl ∘ γ) hK _ _
    ⟨Sum.forall.2 ⟨hx.2.2.1, hx'⟩, _, isClopen_range_inl, fun a => ⟨π a, rfl⟩,
      (FurtherNotions.ClassicalTrace.isShearCoordinates_restrictClopen_inl _).2 hx⟩
    ⟨M, FurtherNotions.ClassicalTrace.isHolonomyLift_comp Topology.IsOpenEmbedding.inl
      isClopen_range_inl.1 hM, rfl⟩

/-- Outside the source's surfaces: the empty surface has no closed curve, so every homomorphism
is a classical trace. -/
theorem isClassicalTrace_of_isEmpty [IsEmpty S] (o : Manifold.Orientation (𝓡∂ 2) S)
    (lam : Surface.IdealTriangulation S F E)
    (τ : (Skein.CoarseStatedSkein o ℂ ((1 : ℂˣ)⁻¹ ^ 2))ᵐᵒᵖ →ₐ[ℂ]
      ↥(Skein.ChekhovFock.balanced (1 : ℂˣ) lam.side)) :
    IsClassicalTrace o lam τ :=
  fun _ _ _ _ _ γ _ => isEmptyElim (γ 0)

end General

/-! ### The codomain -/

/-- The codomain of a classical trace is the same whether it is written `Z¹_λ`, the balanced
Laurent polynomials, as in Theorem 1 of the source, or as the part of the square root fraction
algebra `Ẑ¹_λ` made of Laurent polynomials, as in its introduction: a homomorphism into the
fraction algebra takes all its values in the Laurent polynomials if and only if it is the
composite of a homomorphism into the balanced algebra with the inclusion, which is then
unique. -/
theorem laurentValued_iff_existsUnique_balanced {F E A : Type*} [Fintype F] [Ring A]
    [Algebra ℂ A] (side : F → Fin 3 → E)
    (T : A →ₐ[ℂ] ↥(Skein.ChekhovFock.balancedFraction (1 : ℂˣ) side)) :
    (∀ a, ∃ P : Skein.ChekhovFock ℂ 1 side,
        (T a : Skein.QuantumTorus.FractionField ℂ 1 (Surface.edgeForm side)) =
          Skein.QuantumTorus.toFractionField 1 (Surface.edgeForm side) P) ↔
      ∃! τ : A →ₐ[ℂ] ↥(Skein.ChekhovFock.balanced (1 : ℂˣ) side),
        ∀ a, (T a : Skein.QuantumTorus.FractionField ℂ 1 (Surface.edgeForm side)) =
          Skein.QuantumTorus.toFractionField 1 (Surface.edgeForm side)
            (τ a : Skein.ChekhovFock ℂ 1 side) := by
  constructor
  · intro h
    choose P hP using h
    have hb : ∀ a, P a ∈ Skein.ChekhovFock.balanced (1 : ℂˣ) side := fun a =>
      (Skein.ChekhovFock.toFractionField_mem_balancedFraction_iff 1 side).1 (hP a ▸ (T a).2)
    refine ⟨AlgHom.ofLinearMap
      { toFun := fun a => ⟨P a, hb a⟩
        map_add' := fun a b => Subtype.ext (Skein.QuantumTorus.toFractionField_injective ?_)
        map_smul' := fun c a => Subtype.ext (Skein.QuantumTorus.toFractionField_injective ?_) }
      (Subtype.ext (Skein.QuantumTorus.toFractionField_injective ?_))
      (fun a b => Subtype.ext (Skein.QuantumTorus.toFractionField_injective ?_)),
      fun a => hP a, fun τ hτ => AlgHom.ext fun a =>
        Subtype.ext (Skein.QuantumTorus.toFractionField_injective ((hτ a).symm.trans (hP a)))⟩
    all_goals simp [← hP]
  · rintro ⟨τ, hτ, -⟩ a
    exact ⟨_, hτ a⟩

/-- The polynomial of Lemma 4 for the core loop of the annulus is balanced: in each of the two
faces the two interior edges occur once, with odd exponents, beside a boundary edge with the
exponent `0`.  So it lies in `Z¹_λ`, and in `Ẑ¹_λ` as a fraction with the denominator `1`. -/
theorem annulus_stateSum_mem_balanced :
    Skein.ChekhovFock.monomial (1 : ℂˣ) annulusTriangulation.side ![1, 1, 0, 0] +
        Skein.ChekhovFock.monomial 1 _ ![-1, 1, 0, 0] +
        Skein.ChekhovFock.monomial 1 _ ![-1, -1, 0, 0] ∈
      Skein.ChekhovFock.balanced (1 : ℂˣ) annulusTriangulation.side := by
  refine add_mem (add_mem ?_ ?_) ?_ <;>
    · refine Skein.ChekhovFock.monomial_mem_balanced _ _ ?_
      change ∀ f, Even _
      unfold annulusTriangulation
      decide

/-! ### The sphere with three punctures -/

/-- The complete hyperbolic structure of the sphere with three punctures, glued from two ideal
triangles along their three sides and covered by the upper half-plane with the identity as
developing map, has the shear coordinates `1, 1, 1` and no others. -/
theorem isShearCoordinates_sphere_iff (x : Fin 3 → ℝ) :
    IsShearCoordinates Hyperbolic.Pleated.sphereTriangulation
      (Hyperbolic.Pleated.sphereProj : ℍ → Surface.IdealRealization Hyperbolic.Pleated.sphereSide)
      (id : ℍ → ℍ) x ↔ x = fun _ => 1 :=
  ⟨fun h => ShearSanity.isShearCoordinates_unique _ _ _ _ _ h isShearCoordinates_sphereProj,
    fun h => h ▸ isShearCoordinates_sphereProj⟩

/-- The source's value on the sphere with three punctures: for the complete structure, the trace
along the loop covered by a hyperbolic circle inside a face, a small circle that bounds a disc,
is `-2`. -/
theorem isTraceAlong_sphereLoop (v : ℝ) :
    IsTraceAlong
      (Hyperbolic.Pleated.sphereProj : ℍ → Surface.IdealRealization Hyperbolic.Pleated.sphereSide)
      (id : ℍ → ℍ) sphereLoop v ↔ v = -2 := by
  constructor
  · rintro ⟨M, hM, rfl⟩
    rw [HolonomyLiftSanity.isHolonomyLift_trace_eq _ _ _ _ M isHolonomyLift_sphereLoop hM]
    simp
  · rintro rfl
    exact ⟨-1, isHolonomyLift_sphereLoop, by simp⟩

/-- The sphere with three punctures is a surface without boundary, and its complete metric has
the shear coordinates `1, 1, 1`: a classical trace of it sends every knot to a polynomial whose
value at `1, 1, 1` is the trace of the canonical lift of the holonomy along the projection of
the knot. -/
theorem eval_sphere
    (o : Manifold.Orientation (𝓡∂ 2)
      (Surface.IdealRealization Hyperbolic.Pleated.sphereSide))
    (τ : (Skein.CoarseStatedSkein o ℂ ((1 : ℂˣ)⁻¹ ^ 2))ᵐᵒᵖ →ₐ[ℂ]
      ↥(Skein.ChekhovFock.balanced (1 : ℂˣ) Hyperbolic.Pleated.sphereTriangulation.side))
    (hτ : IsClassicalTrace o Hyperbolic.Pleated.sphereTriangulation τ)
    (K : Skein.StatedSurfaceTangle (𝓡∂ 2)
      (Surface.IdealRealization Hyperbolic.Pleated.sphereSide))
    (γ : ℝ → Surface.IdealRealization Hyperbolic.Pleated.sphereSide) (M : SL(2, ℝ))
    (hK : K.IsVerticalKnot γ) (hM : IsHolonomyLift Hyperbolic.Pleated.sphereProj id γ M) :
    shearEval 1 Hyperbolic.Pleated.sphereTriangulation.side (fun _ => 1)
        (τ (op (Skein.CoarseStatedSkein.mk o ℂ _ K)) :
          Skein.ChekhovFock ℂ 1 Hyperbolic.Pleated.sphereTriangulation.side) =
      ((Matrix.trace (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ) : ℂ) :=
  hτ K ℍ Hyperbolic.Pleated.sphereProj id γ hK _ _ isShearCoordinates_sphereProj ⟨M, hM, rfl⟩

/-- **A real instance on a surface without boundary.**  The complete hyperbolic structure of the
sphere with three punctures has the shear coordinates `1, 1, 1`, and a hyperbolic circle inside
one face carries a knot with vertical framing, along which the canonical lift of the holonomy is
minus the identity.  So every classical trace of the sphere with three punctures sends this knot
to a polynomial with the value `-2` at the coordinates `1, 1, 1`: the value of the source on a
small circle that bounds a disc, which is also the value at `A = 1` of the factor `-(A² + A⁻²)`
of the relation of the trivial knot. -/
theorem eval_sphereKnot
    (o : Manifold.Orientation (𝓡∂ 2)
      (Surface.IdealRealization Hyperbolic.Pleated.sphereSide))
    (τ : (Skein.CoarseStatedSkein o ℂ ((1 : ℂˣ)⁻¹ ^ 2))ᵐᵒᵖ →ₐ[ℂ]
      ↥(Skein.ChekhovFock.balanced (1 : ℂˣ) Hyperbolic.Pleated.sphereTriangulation.side))
    (hτ : IsClassicalTrace o Hyperbolic.Pleated.sphereTriangulation τ) :
    shearEval 1 Hyperbolic.Pleated.sphereTriangulation.side (fun _ => 1)
        (τ (op (Skein.CoarseStatedSkein.mk o ℂ _ (sphereKnot ℤˣ))) :
          Skein.ChekhovFock ℂ 1 Hyperbolic.Pleated.sphereTriangulation.side) = -2 := by
  rw [eval_sphere o τ hτ (sphereKnot ℤˣ) sphereLoop (-1) (isVerticalKnot_sphereKnot ℤˣ)
    isHolonomyLift_sphereLoop]
  simp

/-- The product on the sphere with three punctures: a classical trace sends the square of the
class of the knot over the circle to a polynomial with the value `4` at the coordinates
`1, 1, 1`. -/
theorem eval_sphereKnot_mul_self
    (o : Manifold.Orientation (𝓡∂ 2)
      (Surface.IdealRealization Hyperbolic.Pleated.sphereSide))
    (τ : (Skein.CoarseStatedSkein o ℂ ((1 : ℂˣ)⁻¹ ^ 2))ᵐᵒᵖ →ₐ[ℂ]
      ↥(Skein.ChekhovFock.balanced (1 : ℂˣ) Hyperbolic.Pleated.sphereTriangulation.side))
    (hτ : IsClassicalTrace o Hyperbolic.Pleated.sphereTriangulation τ) :
    shearEval 1 Hyperbolic.Pleated.sphereTriangulation.side (fun _ => 1)
        (τ (op (Skein.CoarseStatedSkein.mk o ℂ _ (sphereKnot ℤˣ)) *
            op (Skein.CoarseStatedSkein.mk o ℂ _ (sphereKnot ℤˣ))) :
          Skein.ChekhovFock ℂ 1 Hyperbolic.Pleated.sphereTriangulation.side) = 4 := by
  rw [eval_mul o _ τ hτ ℍ Hyperbolic.Pleated.sphereProj id _ isShearCoordinates_sphereProj
    (sphereKnot ℤˣ) (sphereKnot ℤˣ) sphereLoop sphereLoop (-2) (-2)
    (isVerticalKnot_sphereKnot ℤˣ) (isVerticalKnot_sphereKnot ℤˣ)
    ((isTraceAlong_sphereLoop _).2 rfl) ((isTraceAlong_sphereLoop _).2 rfl)]
  norm_num

/-- A homomorphism of the sphere with three punctures whose value on the knot over the circle,
at the shear coordinates `1, 1, 1` of the complete structure, is not `-2` is not a classical
trace.  The circle lies inside one face; the sign of the trace is tested on the knot round a
puncture, in `not_isClassicalTrace_of_apply_cuspKnot_eq`. -/
theorem not_isClassicalTrace_of_eval_sphereKnot_ne
    (o : Manifold.Orientation (𝓡∂ 2)
      (Surface.IdealRealization Hyperbolic.Pleated.sphereSide))
    (τ : (Skein.CoarseStatedSkein o ℂ ((1 : ℂˣ)⁻¹ ^ 2))ᵐᵒᵖ →ₐ[ℂ]
      ↥(Skein.ChekhovFock.balanced (1 : ℂˣ) Hyperbolic.Pleated.sphereTriangulation.side))
    (h : shearEval 1 Hyperbolic.Pleated.sphereTriangulation.side (fun _ => 1)
        (τ (op (Skein.CoarseStatedSkein.mk o ℂ _ (sphereKnot ℤˣ))) :
          Skein.ChekhovFock ℂ 1 Hyperbolic.Pleated.sphereTriangulation.side) ≠ -2) :
    ¬ IsClassicalTrace o Hyperbolic.Pleated.sphereTriangulation τ :=
  fun hτ => h (eval_sphereKnot o τ hτ)

/-- A homomorphism of the sphere with three punctures that sends the knot over the circle to the
constant polynomial `2` or to the unit `1` is not a classical trace: its value at the
coordinates `1, 1, 1` is not `-2`. -/
theorem not_isClassicalTrace_of_apply_sphereKnot_eq
    (o : Manifold.Orientation (𝓡∂ 2)
      (Surface.IdealRealization Hyperbolic.Pleated.sphereSide))
    (τ : (Skein.CoarseStatedSkein o ℂ ((1 : ℂˣ)⁻¹ ^ 2))ᵐᵒᵖ →ₐ[ℂ]
      ↥(Skein.ChekhovFock.balanced (1 : ℂˣ) Hyperbolic.Pleated.sphereTriangulation.side))
    (h : τ (op (Skein.CoarseStatedSkein.mk o ℂ _ (sphereKnot ℤˣ))) = 2 ∨
      τ (op (Skein.CoarseStatedSkein.mk o ℂ _ (sphereKnot ℤˣ))) = 1) :
    ¬ IsClassicalTrace o Hyperbolic.Pleated.sphereTriangulation τ := by
  refine not_isClassicalTrace_of_eval_sphereKnot_ne o τ ?_
  rcases h with h | h
  · have e : (2 : Skein.ChekhovFock ℂ 1 Hyperbolic.Pleated.sphereTriangulation.side) =
        (2 : ℂ) • 1 := by
      rw [two_smul, one_add_one_eq_two]
    rw [h, show ((2 : ↥(Skein.ChekhovFock.balanced (1 : ℂˣ)
        Hyperbolic.Pleated.sphereTriangulation.side)) :
          Skein.ChekhovFock ℂ 1 Hyperbolic.Pleated.sphereTriangulation.side) = 2 from rfl, e,
      map_smul, ShearEvaluationSanity.shearEval_one]
    norm_num
  · rw [h, Subalgebra.coe_one, ShearEvaluationSanity.shearEval_one]
    norm_num

/-- A loop round a puncture: for the complete structure of the sphere with three punctures, the
trace along the loop that goes round a puncture through the two faces is `2`.  The loop is
covered by a curve of the upper half-plane that the translation `z ↦ z + 2` moves along itself;
the canonical lift of the holonomy is the matrix of this translation, with the entries
`1, 2, 0, 1`, and not its opposite.  In Lemma 3 of the source a curve that crosses two edges and
turns twice to the same side has, for the shear parameters `1`, the square of a unipotent
matrix, of trace `2`. -/
theorem isTraceAlong_cuspLoop (v : ℝ) :
    IsTraceAlong
      (Hyperbolic.Pleated.sphereProj : ℍ → Surface.IdealRealization Hyperbolic.Pleated.sphereSide)
      (id : ℍ → ℍ) cuspLoop v ↔ v = 2 := by
  constructor
  · rintro ⟨M, hM, rfl⟩
    rw [HolonomyLiftSanity.isHolonomyLift_trace_eq _ _ _ _ M isHolonomyLift_cuspLoop hM,
      HolonomyLiftSanity.trace_trans]
  · rintro rfl
    exact ⟨_, isHolonomyLift_cuspLoop, (HolonomyLiftSanity.trace_trans _).symm⟩

/-- **The knot round a puncture, on a surface without boundary.**  The loop round a puncture of
the sphere with three punctures carries a knot with vertical framing, and for the complete
structure, with the shear coordinates `1, 1, 1`, the canonical lift of the holonomy along the
loop is the translation matrix with the entries `1, 2, 0, 1`.  So every classical trace of the
sphere with three punctures sends this knot to a polynomial with the value `2` at the
coordinates `1, 1, 1`, where its value on the knot over the circle inside a face is `-2`. -/
theorem eval_cuspKnot
    (o : Manifold.Orientation (𝓡∂ 2)
      (Surface.IdealRealization Hyperbolic.Pleated.sphereSide))
    (τ : (Skein.CoarseStatedSkein o ℂ ((1 : ℂˣ)⁻¹ ^ 2))ᵐᵒᵖ →ₐ[ℂ]
      ↥(Skein.ChekhovFock.balanced (1 : ℂˣ) Hyperbolic.Pleated.sphereTriangulation.side))
    (hτ : IsClassicalTrace o Hyperbolic.Pleated.sphereTriangulation τ) :
    shearEval 1 Hyperbolic.Pleated.sphereTriangulation.side (fun _ => 1)
        (τ (op (Skein.CoarseStatedSkein.mk o ℂ _ (cuspKnot ℤˣ))) :
          Skein.ChekhovFock ℂ 1 Hyperbolic.Pleated.sphereTriangulation.side) = 2 := by
  rw [eval_sphere o τ hτ (cuspKnot ℤˣ) cuspLoop (trans 2) (isVerticalKnot_cuspKnot ℤˣ)
    isHolonomyLift_cuspLoop, HolonomyLiftSanity.trace_trans]
  norm_num

/-- A classical trace of the sphere with three punctures does not send the knot round a puncture
and the knot over the circle inside a face to the same polynomial: the values at the
coordinates `1, 1, 1` are `2` and `-2`. -/
theorem apply_cuspKnot_ne_apply_sphereKnot
    (o : Manifold.Orientation (𝓡∂ 2)
      (Surface.IdealRealization Hyperbolic.Pleated.sphereSide))
    (τ : (Skein.CoarseStatedSkein o ℂ ((1 : ℂˣ)⁻¹ ^ 2))ᵐᵒᵖ →ₐ[ℂ]
      ↥(Skein.ChekhovFock.balanced (1 : ℂˣ) Hyperbolic.Pleated.sphereTriangulation.side))
    (hτ : IsClassicalTrace o Hyperbolic.Pleated.sphereTriangulation τ) :
    τ (op (Skein.CoarseStatedSkein.mk o ℂ _ (cuspKnot ℤˣ))) ≠
      τ (op (Skein.CoarseStatedSkein.mk o ℂ _ (sphereKnot ℤˣ))) := by
  intro h
  have h1 := eval_cuspKnot o τ hτ
  rw [h, eval_sphereKnot o τ hτ] at h1
  norm_num at h1

/-- A homomorphism of the sphere with three punctures whose value on the knot round a puncture,
at the shear coordinates `1, 1, 1` of the complete structure, is not `2` is not a classical
trace. -/
theorem not_isClassicalTrace_of_eval_cuspKnot_ne
    (o : Manifold.Orientation (𝓡∂ 2)
      (Surface.IdealRealization Hyperbolic.Pleated.sphereSide))
    (τ : (Skein.CoarseStatedSkein o ℂ ((1 : ℂˣ)⁻¹ ^ 2))ᵐᵒᵖ →ₐ[ℂ]
      ↥(Skein.ChekhovFock.balanced (1 : ℂˣ) Hyperbolic.Pleated.sphereTriangulation.side))
    (h : shearEval 1 Hyperbolic.Pleated.sphereTriangulation.side (fun _ => 1)
        (τ (op (Skein.CoarseStatedSkein.mk o ℂ _ (cuspKnot ℤˣ))) :
          Skein.ChekhovFock ℂ 1 Hyperbolic.Pleated.sphereTriangulation.side) ≠ 2) :
    ¬ IsClassicalTrace o Hyperbolic.Pleated.sphereTriangulation τ :=
  fun hτ => h (eval_cuspKnot o τ hτ)

/-- The sign of the trace is part of the definition, on a surface without boundary too: a
homomorphism of the sphere with three punctures that sends the knot round a puncture to the
constant polynomial `-2`, the trace with the other sign, is not a classical trace, and neither
is one that sends it to the unit `1`. -/
theorem not_isClassicalTrace_of_apply_cuspKnot_eq
    (o : Manifold.Orientation (𝓡∂ 2)
      (Surface.IdealRealization Hyperbolic.Pleated.sphereSide))
    (τ : (Skein.CoarseStatedSkein o ℂ ((1 : ℂˣ)⁻¹ ^ 2))ᵐᵒᵖ →ₐ[ℂ]
      ↥(Skein.ChekhovFock.balanced (1 : ℂˣ) Hyperbolic.Pleated.sphereTriangulation.side))
    (h : τ (op (Skein.CoarseStatedSkein.mk o ℂ _ (cuspKnot ℤˣ))) = -2 ∨
      τ (op (Skein.CoarseStatedSkein.mk o ℂ _ (cuspKnot ℤˣ))) = 1) :
    ¬ IsClassicalTrace o Hyperbolic.Pleated.sphereTriangulation τ := by
  refine not_isClassicalTrace_of_eval_cuspKnot_ne o τ ?_
  rcases h with h | h
  · have e : (-2 : Skein.ChekhovFock ℂ 1 Hyperbolic.Pleated.sphereTriangulation.side) =
        -((2 : ℂ) • 1) := by
      rw [two_smul, one_add_one_eq_two]
    rw [h, show ((-2 : ↥(Skein.ChekhovFock.balanced (1 : ℂˣ)
        Hyperbolic.Pleated.sphereTriangulation.side)) :
          Skein.ChekhovFock ℂ 1 Hyperbolic.Pleated.sphereTriangulation.side) = -2 from rfl, e,
      map_neg, map_smul, ShearEvaluationSanity.shearEval_one]
    norm_num
  · rw [h, Subalgebra.coe_one, ShearEvaluationSanity.shearEval_one]
    norm_num

/-! ### Two disjoint spheres with three punctures -/

open Hyperbolic.Pleated in
/-- **A real instance on a surface that is not connected.**  On two disjoint spheres with three
punctures the loop round a puncture of the first one carries a knot with vertical framing, and every
classical trace sends it to a polynomial with the value `2` at the shear coordinates `1, 1, 1` of
the first sphere and any positive numbers on the edges of the second one. -/
theorem eval_twoSpheres
    (o : Manifold.Orientation (𝓡∂ 2)
      (Surface.IdealRealization sphereSide ⊕ Surface.IdealRealization sphereSide))
    (τ : (Skein.CoarseStatedSkein o ℂ ((1 : ℂˣ)⁻¹ ^ 2))ᵐᵒᵖ →ₐ[ℂ]
      ↥(Skein.ChekhovFock.balanced (1 : ℂˣ) (sphereTriangulation.sum sphereTriangulation).side))
    (hτ : IsClassicalTrace o (sphereTriangulation.sum sphereTriangulation) τ) :
    ∃ K : Skein.StatedSurfaceTangle (𝓡∂ 2)
        (Surface.IdealRealization sphereSide ⊕ Surface.IdealRealization sphereSide),
      K.IsVerticalKnot (Sum.inl ∘ cuspLoop) ∧ ∀ x : Fin 3 → ℝ, (∀ e, 0 < x e) →
        shearEval 1 (sphereTriangulation.sum sphereTriangulation).side (Sum.elim (fun _ => 1) x)
          (τ (op (Skein.CoarseStatedSkein.mk o ℂ _ K)) :
            Skein.ChekhovFock ℂ 1 (sphereTriangulation.sum sphereTriangulation).side) = 2 := by
  obtain ⟨K, hK⟩ : ∃ K : Skein.StatedSurfaceTangle (𝓡∂ 2)
      (Surface.IdealRealization sphereSide ⊕ Surface.IdealRealization sphereSide),
      K.IsVerticalKnot (Sum.inl ∘ cuspLoop) := by
    refine Checks.VerticalKnot.exists_isVerticalKnot (ContMDiff.inl.comp contMDiff_cuspLoop)
      (fun t => congrArg Sum.inl (periodic_cuspLoop t)) (fun t => ?_)
      (fun _ => BoundarylessManifold.isInteriorPoint) ?_
    · rw [mfderiv_comp t hasMFDerivAt_inl.mdifferentiableAt
        (contMDiff_cuspLoop.mdifferentiable (by simp) t), hasMFDerivAt_inl.mfderiv]
      exact mfderiv_cuspLoop_ne_zero t
    · convert Set.finite_empty
      refine Set.eq_empty_of_forall_notMem fun t ⟨ht, t', ht', hne, h⟩ => hne ?_
      obtain ⟨k, hk⟩ := exists_int_of_cuspLoop_eq (Sum.inl_injective h)
      have h1 : |(k : ℝ)| < 1 := by
        rw [abs_lt]
        constructor <;> linarith [ht.1, ht.2, ht'.1, ht'.2]
      have h2 : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
      rw [hk, h2, Int.cast_zero, add_zero]
  refine ⟨K, hK, fun x hx => ?_⟩
  rw [eval_sum o _ _ τ hτ ℍ sphereProj id _ x isShearCoordinates_sphereProj hx K cuspLoop
    (trans 2) hK isHolonomyLift_cuspLoop, HolonomyLiftSanity.trace_trans]
  norm_num

end ClassicalTraceSanity

end Teichmuller
