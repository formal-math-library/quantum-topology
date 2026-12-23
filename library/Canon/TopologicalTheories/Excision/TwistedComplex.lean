/-
Singular instanton homology of a link in a closed 3-manifold for the gauge group enlarged by a
group of mod 2 classes.
-/
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Canon.TopologicalTheories.Excision.Setting
import Canon.TopologicalTheories.Excision.SignClass
import Canon.TopologicalTheories.Excision.SignedQuotient
import Canon.InstantonFloer.Orientation
import Canon.InstantonFloer.Webs.FloerComplex
import Canon.Manifold.ChartFrame

/-!
# The instanton homology `I^ω(Y, K)^φ`

Let `Y` be a closed oriented 3-manifold, possibly disconnected or empty, `K` a link in it, `w` a
1-manifold with ends on `K` that is dual to `w₂`, and `φ` a subgroup of `H¹(Y; ℤ/2)`.  Singular
bundle data are marking data `(Y, w)` on the bifold with singular set `K`, so connections,
perturbations, critical points and trajectories are those of `Canon.InstantonFloer.Webs`.  The
points of the configuration space are the marked connections up to the isomorphisms whose
obstruction to determinant one lies in `φ`.

The signs come from a translation-invariant almost complex structure of the cylinder, given by the
field `J(∂/∂t)`, a vector field of length one on the bifold.  A critical point is oriented by a
framing of the operator that is complex linear at `-∞` and is the linearised operator of the
critical point at `+∞`, and the chain group is the sum over the critical points of the infinite
cyclic groups on their two orientations.  It is presented by all framed critical connections,
so no representatives are chosen.

## Main definitions

* `FarTopology.Excision.OrbifoldField`: unit vector fields of a bifold.
* `FarTopology.Excision.pathOperator`, `endOperator`: the operators that orient trajectories and
  critical points.
* `FarTopology.Excision.TwistedFloerData`: metric, invariant good perturbation and field.
* `FarTopology.Excision.TwistedFloerData.Chain`, `differential`, `homology`: the complex
  `C(Y, K, P)^φ` and its homology `I^ω(Y, K)^φ`.
-/

open scoped Manifold ContDiff
open Set Module
open InstantonWeb
open SingularInstanton (Border TransportSign relSign)

noncomputable section

namespace FarTopology.Excision

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] {K w : Set Y} {A : BifoldAtlas 3 I Y K}

/-- At the regular points the charts carry the standard orientation of Euclidean space to `o`. -/
def IsPositiveAtlas [IsManifold I ∞ Y] (o : Manifold.Orientation I Y)
    (A : BifoldAtlas 3 I Y K) : Prop :=
  ∀ i x, A.IsRegularPoint i x →
    Manifold.frameSign (o.toFun (A.chart i x)) (fun k => mfderiv 𝓘(ℝ, Coord 3) I (A.chart i) x
      (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin k) (1 : ℝ))) = 1

/-- An orbifold structure on `(Y, K)` for the oriented manifold `Y`: charts that preserve
orientation among themselves and are positive for the orientation of `Y`. Every link in a closed
oriented 3-manifold has one, with convex charts and an orbifold metric:
`GaugeAnalysis.TwistedLinkAtlas.exists_positiveAtlas`.

See more: kronheimer-mrowka-unknot-detector p.36 ; standard
Convention: the charts are positive for the orientation of `Y`, which the source's `Y` has; the orbifold has order two along the link (cone angle `π`), and no vertices. -/
structure PositiveAtlas [IsManifold I ∞ Y] (o : Manifold.Orientation I Y) (K : Set Y) where
  /-- The charts. -/
  atlas : BifoldAtlas 3 I Y K
  /-- They are positive. -/
  isPositive : IsPositiveAtlas o atlas
  /-- They preserve orientation among themselves. -/
  isOriented : atlas.IsOriented

/-- A vector field of length one on a bifold, by its components in the orbifold charts, smooth up
to the singular points and carried into itself by the changes of charts, hence by the local
groups.  Along the singular link it is tangent to the link.  It stands for the almost complex
structure `J` of the cylinder that is invariant under translation and has `J(∂/∂t)` this field: by
`FarTopology.Excision.exists_orbifoldField_iff` these fields are the `J(∂/∂t)` of the invariant `J`
that are orthogonal for the product metric and positive, and the field determines `J`
(`FarTopology.Excision.complexStructure_eq_of_field_eq`); every invariant `J` is homotopic to one of
these (`FarTopology.Excision.IsInvariantComplexStructure.exists_homotopy`).

See more: kronheimer-mrowka-unknot-detector p.63
Convention: `J` is taken orthogonal for the product metric, so it is the same as such a field; up to homotopy every `J` is of this kind. -/
structure OrbifoldField (g : BifoldMetric A) where
  /-- The components. -/
  toFun : A.Index → Coord 3 → Coord 3
  /-- They are smooth. -/
  contDiffOn_toFun : ∀ i, ContDiffOn ℝ ∞ (toFun i) (A.domain i)
  /-- The length is one. -/
  unit : ∀ i, ∀ x ∈ A.domain i, ∑ μ, ∑ ν, g.gram i x μ ν * toFun i x μ * toFun i x ν = 1
  /-- The changes of charts carry the components into each other. -/
  fderiv_lift : ∀ i j U ψ, A.IsLift i j U ψ → ∀ r ∈ U, fderiv ℝ ψ r (toFun i r) = toFun j (ψ r)

/-- Paths of pairs of a section and a 1-form: forms on the cylinder. -/
abbrev PairPaths (A : BifoldAtlas 3 I Y K) : Type :=
  ℝ → FramePair A

section Operators

variable {g : BifoldMetric A}

/-- The 1-form dual to the field by the metric. -/
def OrbifoldField.flat (ξ : OrbifoldField g) (i : A.Index) (x : Coord 3) (μ : Fin 3) : ℝ :=
  ∑ ν, g.gram i x μ ν * ξ.toFun i x ν

/-- The complex structure `(γ, b) ↦ (-b(ξ), γ ξ♭ + *(ξ♭ ∧ b))` on pairs: left multiplication by
the field, with `(γ, b)` standing for a quaternion. -/
def OrbifoldField.pairI (ξ : OrbifoldField g) (u : FramePair A) : FramePair A :=
  (fun i x => -∑ μ, ξ.toFun i x μ • u.2 i x μ,
    fun i x μ => ξ.flat i x μ • u.1 i x +
      starTwo g (fun j y α β => ξ.flat j y α • u.2 j y β - ξ.flat j y β • u.2 j y α) i x μ)

open Classical in
/-- A pair cut down to the domains of the charts. -/
def restrictToCharts (u : FramePair A) : FramePair A :=
  (fun i x => if x ∈ A.domain i then u.1 i x else 0,
    fun i x μ => if x ∈ A.domain i then u.2 i x μ else 0)

/-- The derivative in time of a path of pairs. -/
def timeDerivative (u : PairPaths A) : PairPaths A :=
  fun t => (fun i x => deriv (fun s => (u s).1 i x) t,
    fun i x μ => deriv (fun s => (u s).2 i x μ) t)

/-- The velocity of a path of connections, as a path of pairs. -/
def velocity (B : ℝ → FrameOneForm A) : PairPaths A :=
  fun t => (0, fun i x μ => deriv (fun s => B s i x μ) t)

/-- A path of pairs moved by the time `c`. -/
def translate (c : ℝ) (u : PairPaths A) : PairPaths A := fun t => u (t - c)

/-- A path of pairs carried by the rotations `τ` of the frames. -/
def conjugateBy (τ : FrameZeroForm A) (u : PairPaths A) : PairPaths A :=
  fun t => (fun i x => τ i x * (u t).1 i x * star (τ i x),
    fun i x μ => τ i x * (u t).2 i x μ * star (τ i x))

variable (A) in
/-- The linear forms that evaluate a path of pairs at a time and a point of a chart. -/
def pointEvaluations : Set (PairPaths A → ℝ) :=
  {q | ∃ (t : ℝ) (i : A.Index) (x : Coord 3) (a : End3) (b : Fin 3 → End3), x ∈ A.domain i ∧
    q = fun u => innerEnd ((u t).1 i x) a + ∑ μ, innerEnd ((u t).2 i x μ) (b μ)}

/-- For the times in `T` a path of pairs grows less than every exponential, with all derivatives,
uniformly on each compact set of each chart. -/
def HasSubexponentialGrowth (T : Set ℝ) (u : PairPaths A) : Prop :=
  ∀ η > 0, ∀ i (C : Set (Coord 3)), IsCompact C → C ⊆ A.domain i → ∀ k : ℕ, ∃ c : ℝ,
    ∀ t ∈ T, ∀ x ∈ C,
      ‖iteratedFDeriv ℝ k (fun p : ℝ × Coord 3 => (u p.1).1 i p.2) (t, x)‖ ≤
          c * Real.exp (η * |t|) ∧
        ∀ μ, ‖iteratedFDeriv ℝ k (fun p : ℝ × Coord 3 => (u p.1).2 i p.2 μ) (t, x)‖ ≤
          c * Real.exp (η * |t|)

/-- The sections over the cylinder on which the orientation operators act: smooth in the orbifold
charts, exponentially decaying towards `+∞` and growing less than every exponential towards `-∞`.
They stand for one small weight on the whole cylinder, so that indices add under gluing although
a complex linear operator at an end may have a kernel. -/
def orientingSections (P : BifoldBundle A) : Set (PairPaths A) :=
  {u | (∀ t, P.IsZeroForm (u t).1 ∧ P.IsOneForm (u t).2) ∧
    (∀ i, ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => (u p.1).1 i p.2) (univ ×ˢ A.domain i) ∧
      ∀ μ, ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => (u p.1).2 i p.2 μ) (univ ×ˢ A.domain i)) ∧
    IsExpSmall (Ici 0) u ∧ HasSubexponentialGrowth (Iic 0) u}

variable (ξ : OrbifoldField g) (π : Perturbation A univ w) {P : BifoldBundle A}
  (L : SpinLift P (univ \ (K ∪ w)))

/-- The operator `(1 - s/2) D - (s/2) I D I` for the extended Hessian `D` at `B`: it is `D` for
`s = 0` and its complex linear part for `s = 1`. -/
def homotopyHessian (s : ℝ) (B : FrameOneForm A) (u : FramePair A) : FramePair A :=
  (1 - s / 2) • extendedHessian g π L B u -
    (s / 2) • ξ.pairI (extendedHessian g π L B (ξ.pairI u))

/-- The homotopy from the linearised operator on the cylinder to a complex linear one, along a path
`B` of connections: at the time `t` it is `d/dt` plus `(1 - s/2) D - (s/2) I D I` for `s = s t`,
where `D` is the extended Hessian at `B t` and `I` the complex structure of the field.  So it is the
linearised operator where `s t = 0` and its complex linear part where `s t = 1`.  That part is
`∂̄_B + ∂̄_B*`, for the almost complex structure of the cylinder which the field gives, plus a
complex linear term of order zero (`FarTopology.Excision.exists_isOrderZero_pathOperator_eq`).  So
the complex orientations of the determinant lines of the two agree, along every path `B` with limits
(`FarTopology.Excision.IsPathBetween.transportSign_iff`), and `∂̄_B + ∂̄_B*` gives the trajectories
the same signs (`FarTopology.Excision.TwistedFloerData.isDolbeaultSign_iff`).
Without perturbation, in flat coordinates with the field `∂/∂x₀`, the operator is the source's
`∂̄ + ∂̄*` (`FarTopology.Excision.pathOperator_flat`).

See more: kronheimer-mrowka-unknot-detector p.62 ; kronheimer-mrowka-unknot-detector p.63
Convention: the complex operator at the end of the homotopy is the complex linear part of the linearised one, which is `∂̄ + ∂̄*` up to order zero; values off the chart domains are zero, and a time derivative that does not exist counts as zero. -/
def pathOperator (B : ℝ → FrameOneForm A) (s : ℝ → ℝ) (u : PairPaths A) : PairPaths A :=
  fun t => restrictToCharts (timeDerivative u t + homotopyHessian ξ π L (s t) (B t) (u t))

/-- The operator of a critical connection `α` on the cylinder: complex linear before the time
`-1` and the linearised operator of `α` after the time `0`.  The orientations of its determinant
are the two elements of `Λ̄(α)`.  They correspond to those of the source's operator, which is
`∂̄_α + ∂̄_α*` before the time `-1`, by exactly one bijection that relates framings which match
(`FarTopology.Excision.TwistedFloerData.existsUnique_equiv_dolbeaultEndOperator`).
The framings that orient a critical point give these orientations:
`FarTopology.Excision.TwistedFloerData.exists_equiv_units`.

See more: kronheimer-mrowka-unknot-detector p.63
Convention: the complex version is the complex linear part for the field; values outside the chart domains are zero, so operators of sections agree when they agree on the charts; where a path has no time derivative, that derivative counts as zero, a default outside the smooth sections of the source. -/
def endOperator (α : FrameOneForm A) : PairPaths A → PairPaths A :=
  pathOperator ξ π L (fun _ => α) fun t => Real.smoothTransition (-t)

end Operators

/-- The border frames `D` on `S` by one equation, which is positive on the vector `v`. -/
def IsPositiveFraming {U : Type*} [AddCommGroup U] [Module ℝ U] (b : Border U U) (D : U → U)
    (S : Set U) (Q : Set (U → ℝ)) (v : U) : Prop :=
  b.m = 0 ∧ b.n = 1 ∧ b.IsFraming D S S Q ∧ ∀ i, 0 < b.Q v i

/-- The homology of a differential on one group: the cycles modulo the boundaries among them. -/
def cyclesModBoundaries {C : Type*} [AddCommGroup C] (d : C →+ C) : AddCommGrpCat :=
  AddCommGrpCat.of (d.ker ⧸ d.range.addSubgroupOf d.ker)

variable (φ : AddSubgroup (signClasses Y))

/-- A `φ`-invariant perturbation: one that descends to the quotient of the marked connections by
`φ`, taking equal values on marked connections that are isomorphic in the gauge group enlarged by
`φ`. Under the `φ`-non-integral condition there are such perturbations for which all critical points
are non-degenerate and the trajectories of index at most two are regular:
`FarTopology.Excision.exists_invariantPerturbation`.

See more: kronheimer-mrowka-unknot-detector p.63
Convention: the action of `φ` is that of the isomorphisms whose obstruction to determinant one lies in `φ`. -/
def IsInvariantPerturbation (π : Perturbation A univ w) : Prop :=
  ∀ (c c' : MarkedConnection A univ w) (τ : FrameZeroForm A), IsTwistedIso φ c c' τ →
    π.eval c.spin c.form = π.eval c'.spin c'.form

/-- The enlarged gauge group acts freely modulo the centre on the critical points: an automorphism
of a critical marked connection is the identity rotation of the frames. -/
def ActsFreely (g : BifoldMetric A) (π : Perturbation A univ w) : Prop :=
  ∀ (c : MarkedConnection A univ w) (τ : FrameZeroForm A), c.form ∈ criticalForms g π c.spin →
    IsTwistedIso φ c c τ → ∀ i, ∀ x ∈ A.domain i, τ i x = 1

/-- Auxiliary data for `I^ω(Y, K)^φ`, the triple `(Y, K, ω)` being a closed oriented 3-manifold
with a link and a 1-manifold dual to `w₂`: a positively oriented bifold structure on `(Y, K)` with
convex charts, over which every bundle has frames, a metric, a finite sum of cylinder functions as a
perturbation, which is invariant under `φ` and 2-good, so that the critical points are
non-degenerate and the trajectories are regular, the enlarged gauge group acting freely on the
critical points, and a field for the almost complex structure that fixes signs. If each component of
`Y` contains a surface as in the `φ`-non-integral condition, such data exist
(`FarTopology.Excision.nonempty_twistedFloerData`), for each bifold structure and metric
(`FarTopology.Excision.exists_invariantPerturbation`). In that case the data with small
perturbations are those whose perturbation is kept by `φ` and regular, for then `φ` acts freely
(`FarTopology.Excision.exists_twistedFloerData_eq_iff`).

See more: kronheimer-mrowka-unknot-detector p.63 ; kronheimer-mrowka-unknot-detector p.36 ; kronheimer-mrowka-tait-colorings-instanton p.18
Convention: regularity is asked up to index 2 (2-good), all the complex uses, as in the sources for finite sums of cylinder functions; freeness, there from φ-non-integrality and small perturbations, is asked of the data, so any triple with it is allowed; non-integrality is left to statements; charts are convex. -/
structure TwistedFloerData (X : TwistedLink) (φ : AddSubgroup (signClasses X.Y)) where
  /-- The orbifold structure. -/
  bifold : PositiveAtlas X.orientation X.link
  /-- Its charts are defined on convex sets. -/
  isConvex : ∀ i, Convex ℝ (bifold.atlas.domain i)
  /-- The metric. -/
  metric : BifoldMetric bifold.atlas
  /-- The perturbation, one that descends to the quotient by `φ`. -/
  invariantPerturbation :
    {π : Perturbation bifold.atlas univ X.curve // IsInvariantPerturbation φ π}
  /-- The critical points and the trajectories of index at most two are regular. -/
  isGood : IsGoodUpTo metric invariantPerturbation.1 2
  /-- The enlarged group acts freely on the critical points. -/
  actsFreely : ActsFreely φ metric invariantPerturbation.1
  /-- The field of the almost complex structure. -/
  field : OrbifoldField metric

namespace TwistedFloerData

variable {X : TwistedLink} {φ : AddSubgroup (signClasses X.Y)} (a : TwistedFloerData X φ)

/-- The charts of the data. -/
abbrev atlas : BifoldAtlas 3 (𝓡 3) X.Y X.link :=
  a.bifold.atlas

/-- The perturbation of the data. -/
abbrev perturbation : Perturbation a.atlas univ X.curve :=
  a.invariantPerturbation.1

/-- A critical point of the data: a critical marked connection. -/
def CriticalPoint : Type _ :=
  {c : MarkedConnection a.atlas univ X.curve //
    c.form ∈ criticalForms a.metric a.perturbation c.spin}

/-- A representative of an oriented critical point: a critical marked connection and a framing of
its operator, which orients the determinant of that operator.  It is not itself the orientation:
that is the class of the framings of relative sign `1` to this one, and its image in `Chain`.  So
the chain group is the sum over the critical points of the infinite cyclic groups on the
orientations of these determinants
(`FarTopology.Excision.TwistedFloerData.exists_equiv_chain_orientations`).

See more: kronheimer-mrowka-unknot-detector p.63
Convention: a representative of an element of `Λ̄(β̄)`, not the element: a critical connection over `β̄` with a framing (finite stabilisation making the operator bijective), many for each of the two orientations; those of relative sign 1, also through the enlarged group, are identified in `Chain`. -/
structure OrientedPoint where
  /-- The critical marked connection. -/
  point : a.CriticalPoint
  /-- The border that orients it. -/
  framing : Border (PairPaths a.atlas) (PairPaths a.atlas)
  /-- It frames the operator of the connection. -/
  isFraming : framing.IsFraming (endOperator a.field a.perturbation point.1.spin point.1.form)
    (orientingSections point.1.bundle) (orientingSections point.1.bundle)
    (pointEvaluations a.atlas)

/-- The connection of a framed point. -/
abbrev OrientedPoint.connection {a : TwistedFloerData X φ} (p : a.OrientedPoint) :
    MarkedConnection a.atlas univ X.curve :=
  p.point.1

variable {a}

/-- Two framed critical points stand for one point of the quotient by `φ`, with orientations
that differ by the sign `ε`: an isomorphism in the enlarged gauge group carries one connection to
the other, and carries the first framing to one of relative sign `ε` to the second. -/
def SamePoint (p q : a.OrientedPoint) (ε : ℤ) : Prop :=
  ∃ τ, IsTwistedIso φ p.connection q.connection τ ∧
    ε = relSign (endOperator a.field a.perturbation q.connection.spin q.connection.form)
      (orientingSections q.connection.bundle) (orientingSections q.connection.bundle)
      (pointEvaluations a.atlas)
      (p.framing.transport (conjugateBy τ) (conjugateBy fun i r => star (τ i r))) q.framing

variable (a) in
/-- The chain group `C(Y, K, P)^φ`: the sum over the critical points `β̄` of the quotient by `φ` of
the infinite cyclic groups whose generators are the two orientations in `Λ̄(β̄)`, presented by all
framed critical connections modulo isomorphism and the relative signs of framings; so an orientation
in `Λ̄(β̄)` is the class of the framings of relative sign `1` to one of them.  It is the sum of the
quotients of the infinite cyclic groups on the two orientations of the determinant lines of the
operators: `FarTopology.Excision.TwistedFloerData.exists_equiv_chain_orientations`.

See more: kronheimer-mrowka-unknot-detector p.63
Convention: the grading is not recorded. -/
abbrev Chain : Type _ :=
  SignedQuotient (SamePoint (a := a))

/-- The time `t - T + 2 r T` along a trajectory that slides from late to early. -/
def slideTime (T r t : ℝ) : ℝ := t - T + 2 * r * T

/-- The trajectory `B` from `p` to `q`, of index one and oriented by translation, has the sign
`σ`: its framing, placed late, followed by that of `p`, placed early, is carried to a complex
framing of the complex linear operator along `B` followed by that of `q`, with the sign `σ`. -/
def IsTrajectorySign (p q : a.OrientedPoint) (B : ℝ → FrameOneForm a.atlas) (σ : ℤ) : Prop :=
  let S := orientingSections p.connection.bundle
  let Q := pointEvaluations a.atlas
  let op := pathOperator a.field a.perturbation p.connection.spin B
  ∃ bB c : Border (PairPaths a.atlas) (PairPaths a.atlas),
    IsPositiveFraming bB (op fun _ => 0) S Q (velocity B) ∧
      c.IsComplexFraming (op fun _ => 1) (fun u t => a.field.pairI (u t))
        (fun u t => a.field.pairI (u t)) S S Q ∧
      ∃ T₀ : ℝ, ∀ T ≥ T₀,
        TransportSign
          (fun r => pathOperator a.field a.perturbation p.connection.spin
            (fun t => B (slideTime T r t)) fun t => Real.smoothTransition (-slideTime (-T) r t))
          S S Q
          ((bB.transport (translate T) (translate (-T))).append
            (p.framing.transport (translate (-T)) (translate T)))
          ((c.transport (translate (-T)) (translate T)).append
            (q.framing.transport (translate T) (translate (-T))))
          σ

/-- The orbit `O` under translation is that of a trajectory of index one that leaves the
connection of `p` and arrives, on the same marked bundle, at that of `q`, with the sign `σ`. -/
def IsIncidence (p : a.OrientedPoint) (O : Set (ℝ → FrameOneForm a.atlas)) (q : a.OrientedPoint)
    (σ : ℤ) : Prop :=
  ∃ (B : ℝ → FrameOneForm a.atlas) (hβ : p.connection.bundle.IsConnection q.connection.form),
    q.connection = ⟨p.connection.bundle, q.connection.form, hβ, p.connection.spin,
      p.connection.isMarking⟩ ∧
    O = range (fun c : ℝ => fun t => B (t + c)) ∧
      IsFlowLine a.metric a.perturbation p.connection.spin p.connection.form q.connection.form B ∧
      HasIndex a.metric a.perturbation p.connection.spin B 1 ∧ IsTrajectorySign p q B σ

variable (a)

/-- The differential of `C(Y, K, P)^φ`: an oriented critical point goes to the sum, over the
trajectories of index one that leave it, up to translation, of their end points with their signs.
For the groups `φ` of an excision along tori, under its non-integral condition, there are finitely
many of these trajectories, each has one end with its sign, and the differential takes the point to
their sum: `FarTopology.Excision.TwistedFloerData.exists_differential_point_eq_sum`. Its square is
then zero: `FarTopology.Excision.TwistedFloerData.differential_comp_differential`.

See more: kronheimer-mrowka-unknot-detector p.36 ; kronheimer-mrowka-unknot-detector p.63
Convention: trajectories are oriented by translation, positive on `dB/dt`, their framing placed before that of the start point; they leave one representative (met once, by freeness); infinite sums, unsigned or representative-dependent ones give `0`, which compactness and orientability exclude. -/
def differential : a.Chain →+ a.Chain :=
  countHom SamePoint SamePoint IsIncidence

/-- The singular instanton homology `I^ω(Y, K)^φ` with integer coefficients, for the gauge group
enlarged by `φ` and the auxiliary data `a`: the homology of `C(Y, K, P)^φ`. For the 3-torus and the
dual of a torus that meets the circle `w` once it is `ℤ`, as in the source:
`FarTopology.Excision.TorusValue.homology_equiv_int`.

See more: kronheimer-mrowka-unknot-detector p.64
Convention: a function of the data; the cycles modulo the boundaries among them, so that it is defined before `∂ ∘ ∂ = 0` is proved. -/
def homology : AddCommGrpCat :=
  cyclesModBoundaries (differential a)

end TwistedFloerData

end FarTopology.Excision
