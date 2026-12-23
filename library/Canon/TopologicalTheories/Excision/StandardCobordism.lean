/-
The standard cobordism of an excision along tori, with its almost complex structure.
-/
import Canon.TopologicalTheories.Excision.Cobordism
import Canon.TopologicalTheories.Excision.Setting
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# The standard excision cobordism

The cobordism `W` of an excision along tori is glued from the line times the complement of the
two tori and from a neck, the torus times the plane.  The square `z ↦ z²` identifies each of the
two halves into which `Im z² = 0` and the sign of `Im z` cut the plane with the line times one
side of a collar, so the four rays of `Im z² = 0` lie over the two tori at the early end and over
the two new tori at the late end.  The plane, cut off by the four hyperbola branches
`|Im z²| = 1`, is the eight-cornered region `U` of the construction; the branches carry the
hypersurfaces whose duals generate the group of classes of `W`.

## Main definitions

* `FarTopology.Excision.TorusExcision.StandardCobordism`: the manifold `W`, with `left`, `right`,
  `surface`, `curve` and `slices`.
* `FarTopology.Excision.TorusExcision.IsAdapted`, `Data`, `IsTransported`: the fields that fix
  signs.
* `FarTopology.Excision.TorusExcision.StandardCobordism.IsProductField`: product structures.
-/

open scoped Manifold ContDiff
open Set InstantonWeb

noncomputable section

namespace FarTopology.Excision

namespace TorusExcision

variable {X X' : TwistedLink} (D : TorusExcision X X')

/-- The field `ξ` is the positive normal of the tori of the collars `c`: at a point of a torus its
inner product with a vector has the sign of the height of the vector in the collar. -/
def IsAdapted.IsPositiveNormal {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {K : Set Y} {A : BifoldAtlas 3 (𝓡 3) Y K}
    {g : BifoldMetric A} (c : Fin 2 → TorusLine → Y) (ξ : OrbifoldField g) : Prop :=
  ∀ i, ∀ x ∈ A.domain i, ∀ k θ, A.chart i x = c k (θ, 0) →
    ∀ (v : Coord 3) (w : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) (h : ℝ),
      mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (A.chart i) x v =
          mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) (c k) (θ, 0) (w, h) →
        SignType.sign (∑ μ, ξ.flat i x μ * v μ) = SignType.sign h

/-- The almost complex structure of `a` makes each `{0} × T` a complex curve with the given
orientation: its vector field `J(∂/∂t)` is the positive normal of the two tori.  By
`FarTopology.Excision.TorusExcision.tfae_complexTori` this holds exactly when `J` maps the tangent
planes of the `{0} × T` to themselves and turns them in the positive sense.

See more: kronheimer-mrowka-unknot-detector p.70
Convention: the structure is given by its field `J(∂/∂t)`; as it is orthogonal, `{0} × T` is a complex curve exactly when this field is normal to `T`, and has the given orientation when it points up the collar. -/
def IsAdapted (a : TwistedFloerData X (dualClasses D.tori)) : Prop :=
  IsAdapted.IsPositiveNormal D.collar a.field

/-- The group `φ` spanned by the duals of the two tori. -/
abbrev Data.group (D : TorusExcision X X') : AddSubgroup (signClasses X.Y) :=
  dualClasses D.tori

/-- Auxiliary data for `I^ω(Y, K)^φ`, with `φ` spanned by the duals of the two tori, whose almost
complex structure `J` makes each `{0} × T` a complex curve with the given orientation: `J` maps its
tangent planes to themselves and turns them in the positive sense, and all data with this property
occur (`FarTopology.Excision.TorusExcision.tfae_complexTori`).

See more: kronheimer-mrowka-unknot-detector p.70
Convention: as for `IsAdapted`, the structure is given by its field `J(∂/∂t)`, the positive normal of the tori. -/
structure Data extends TwistedFloerData X (Data.group D) where
  /-- The field `J(∂/∂t)` is the positive normal of the tori. -/
  isPositiveNormal : IsAdapted.IsPositiveNormal D.collar field

/-- Off `T` and the singular set the map `cut` carries the field `ξ` to a positive multiple of the
field `ξ'`; the factor may change from point to point. -/
def IsTransported.IsCarriedField {Y Y' : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] {K : Set Y} {K' : Set Y'}
    {A : BifoldAtlas 3 (𝓡 3) Y K} {A' : BifoldAtlas 3 (𝓡 3) Y' K'} {g : BifoldMetric A}
    {g' : BifoldMetric A'} (cut : Y → Y') (T : Set Y) (ξ : OrbifoldField g)
    (ξ' : OrbifoldField g') : Prop :=
  ∀ i, ∀ x ∈ A.domain i, ∀ j, ∀ x' ∈ A'.domain j, A.chart i x ∉ T →
    A.chart i x ∉ K → A'.chart j x' = cut (A.chart i x) →
      ∃ c > (0 : ℝ), mfderiv (𝓡 3) (𝓡 3) cut (A.chart i x)
          (mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (A.chart i) x (ξ.toFun i x)) =
        c • mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (A'.chart j) x' (ξ'.toFun j x')

/-- The field of `a'` is obtained from that of `a` by cutting and gluing: off the tori and the
link the identification of the complements carries one to a positive multiple of the other.  Both
have length one, each for its own metric, and the metrics are not tied to each other: if one metric
on `Y'` has such a field, then each has exactly one
(`FarTopology.Excision.TorusExcision.IsTransported.exists_field`).

If an invariant almost complex structure of the cylinder is cut and glued, the data that it gives on
the two sides are related in this way, whatever their metrics are
(`FarTopology.Excision.TorusExcision.isTransported_of_isCutAndGlued`).  Conversely the structures of
the data then have the same two-forms off the tori and the link, up to positive factors
(`FarTopology.Excision.TorusExcision.IsTransported.exists_isPulledBackAt`), and if the
identification is an isometry there, one is the other, cut and glued
(`FarTopology.Excision.TorusExcision.isTransported_iff_complexStructure`).

See more: kronheimer-mrowka-unknot-detector p.70
Convention: the structures of the data are compared through their fields `J(∂/∂t)`, up to positive factors, as each has length one for its own metric; the fields determine them on the ends given the metrics, and the metrics are left free. -/
def IsTransported (a : TwistedFloerData X (dualClasses D.tori))
    (a' : TwistedFloerData X' (dualClasses D.symm.tori)) : Prop :=
  IsTransported.IsCarriedField D.cut D.tori a.field a'.field

/-- The standard excision cobordism from `Y` to `Y'`: a 4-manifold covered by the line times the
complement of the tori and by a neck `T × ℂ`, where `T` is the common torus of parameters.  The
point `z` of the plane with `Im z² ≠ 0` is glued to the time `Re z²` and the height `Im z²` in
the collar of `T₁` if `Im z > 0` and of `T₂` if not.

Every excision has one (`FarTopology.Excision.TorusExcision.nonempty_standardCobordism`), unique up
to a unique diffeomorphism that respects the two pieces
(`FarTopology.Excision.TorusExcision.StandardCobordism.existsUnique_diffeomorph`).  Its two ends are
half cylinders over `Y` and `Y'`, and the part between them is compact
(`FarTopology.Excision.TorusExcision.StandardCobordism.isEndPair`).

See more: kronheimer-mrowka-unknot-detector p.70 ; kronheimer-mrowka-unknot-detector p.71
Convention: half cylinders are attached at both ends and the region `U` is opened to the whole plane. -/
structure StandardCobordism where
  /-- The manifold. -/
  W : Type
  [topologicalSpace : TopologicalSpace W]
  [t2Space : T2Space W]
  [chartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin 4)) W]
  [isManifold : IsManifold (𝓡 4) ∞ W]
  /-- The line times the complement of the tori. -/
  body : ℝ × X.Y → W
  /-- The neck. -/
  neck : (Circle × Circle) × ℂ → W
  /-- The first piece is embedded. -/
  injOn_body : InjOn body (univ ×ˢ D.toriᶜ)
  /-- It is open and smooth. -/
  isLocalDiffeomorphOn_body :
    IsLocalDiffeomorphOn (ModelWithCorners.prod 𝓘(ℝ, ℝ) (𝓡 3)) (𝓡 4) ∞ body (univ ×ˢ D.toriᶜ)
  /-- The neck is embedded. -/
  injective_neck : Function.Injective neck
  /-- It is open and smooth. -/
  isLocalDiffeomorph_neck : IsLocalDiffeomorph (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℂ)) (𝓡 4) ∞ neck
  /-- The two pieces cover. -/
  cover : body '' (univ ×ˢ D.toriᶜ) ∪ range neck = univ
  /-- The gluing. -/
  neck_eq : ∀ θ (z : ℂ), (z ^ 2).im ≠ 0 →
    neck (θ, z) = body ((z ^ 2).re, D.collar (if 0 < z.im then 0 else 1) (θ, (z ^ 2).im))
  /-- Nothing else is glued. -/
  neck_notMem : ∀ θ (z : ℂ), (z ^ 2).im = 0 → neck (θ, z) ∉ body '' (univ ×ˢ D.toriᶜ)

instance (S : D.StandardCobordism) : TopologicalSpace S.W := S.topologicalSpace

instance (S : D.StandardCobordism) : T2Space S.W := S.t2Space

instance (S : D.StandardCobordism) : ChartedSpace (EuclideanSpace ℝ (Fin 4)) S.W := S.chartedSpace

instance (S : D.StandardCobordism) : IsManifold (𝓡 4) ∞ S.W := S.isManifold

namespace StandardCobordism

variable {D} (S : D.StandardCobordism)

/-- The early end: at the time `t < 0` the point `y` off the tori is in the first piece, and the
tori lie over the two imaginary rays of the neck. Together with the late end it is one of the two
ends of `W`, which have a compact part between them:
`FarTopology.Excision.TorusExcision.StandardCobordism.isEndPair`. At negative times the early end is
a diffeomorphism from the half cylinder over `Y` onto an open part of `W`.

See more: kronheimer-mrowka-unknot-detector p.70
Convention: only negative times belong to the end; at the other times the formula gives values that are not used. -/
def left (q : ℝ × X.Y) : S.W :=
  Function.extend (fun p : Fin 2 × (Circle × Circle) => D.collar p.1 (p.2, 0))
    (fun p => S.neck (p.2, (if p.1 = 0 then Complex.I else -Complex.I) * (Real.sqrt |q.1| : ℂ)))
    (fun y => S.body (q.1, y)) q.2

/-- The late end: at the time `t > 0` the point off the new tori is in the first piece, and the
new tori lie over the two real rays of the neck. It covers the points with positive time
(`FarTopology.Excision.right_image_eq`). Together with the early end it is one of the two ends of
`W`, which have a compact part between them:
`FarTopology.Excision.TorusExcision.StandardCobordism.isEndPair`. At positive times the late end is
a diffeomorphism from the half cylinder over the new manifold onto an open part of `W`.

See more: kronheimer-mrowka-unknot-detector p.70
Convention: only positive times belong to the end; at the other times the formula gives values that are not used. -/
def right (q : ℝ × X'.Y) : S.W :=
  Function.extend (fun p : Fin 2 × (Circle × Circle) => D.collar' p.1 (p.2, 0))
    (fun p => S.neck (p.2, (if p.1 = 0 then -1 else 1) * (Real.sqrt |q.1| : ℂ)))
    (fun y => S.body (q.1, D.uncut y)) q.2

/-- The surface `ℝ × K`, which lies off the neck. The cobordism is a bifold with this singular
surface, with a metric that is a product on the two ends:
`FarTopology.Excision.TorusExcision.StandardCobordism.exists_frame`.

See more: kronheimer-mrowka-unknot-detector p.70
Convention: the line takes the place of a closed interval, as half cylinders are attached at both ends. -/
def surface : Set S.W :=
  S.body '' (univ ×ˢ X.link)

/-- The surface dual to `w₂`: the line times `ω` off the tori, and the plane over each of its
crossings with the tori. It is a closed smooth surface with its boundary on `ℝ × K`
(`Supplements.Excision.isSurfaceLocus`) and meets the ends of `W` in `ω` and `ω'`
(`FarTopology.Excision.TorusExcision.StandardCobordism.meetsInCurves`).

See more: kronheimer-mrowka-unknot-detector p.70
Convention: the bundle data of `W` are given by this surface, dual to `w₂`, as those of the ends are by `ω` and `ω'`. -/
def curve : Set S.W :=
  S.body '' (univ ×ˢ (X.curve \ D.tori)) ∪ S.neck '' ((D.feet : Set (Circle × Circle)) ×ˢ univ)

/-- The four hypersurfaces `T × ℝ` over the branches `|Im z²| = 1`: the line times the positive
and negative push-offs of the two tori.  The group of classes of `W` is spanned by their duals,
which count crossings modulo two
(`FarTopology.Excision.TorusExcision.StandardCobordism.exists_dualClasses_eq_closure`).  On the
early end these classes are those of the span of the duals of the tori
(`FarTopology.Excision.TorusExcision.StandardCobordism.exists_restriction_left`,
`GaugeAnalysis.Excision.exists_sliceClass_left`), on the late end those of the span of the duals of the
new tori (`FarTopology.Excision.TorusExcision.StandardCobordism.exists_restriction_right`,
`GaugeAnalysis.Excision.exists_sliceClass_right`), and the isomorphisms that they twist are those which
lift to determinant one off the hypersurfaces (`FarTopology.Excision.isTwistedIso_slices_iff`).

See more: kronheimer-mrowka-unknot-detector p.71
Convention: the push-offs are taken at the heights `-1` and `1` of the collars. -/
def slices : Set S.W :=
  ⋃ k, S.body '' (univ ×ˢ (D.collar k '' (univ ×ˢ ({-1, 1} : Set ℝ))))

end StandardCobordism

variable {D}

/-- Near the part `Im u² = 0` of the plane the structure `J` is a product for the neck `neck`: on
the tori over the points `u` it is one map `j` of the torus, the same for all `u`, and on the
directions of the plane it is one map `k`, the same over all points of the torus, which turns them in
the positive sense. -/
def StandardCobordism.IsProductField.IsNearCore {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W]
    {S₄ : Set W} {A : BifoldAtlas 4 (𝓡 4) W S₄} {g : BifoldMetric A}
    (neck : (Circle × Circle) × ℂ → W) (J : ComplexField g) : Prop :=
  ∃ ε > (0 : ℝ), ∃ (j : Circle × Circle → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) →
      EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) (k : ℂ → ℂ → ℂ),
    (∀ u c, c ≠ 0 → 0 < (k u c / c).im) ∧
    ∀ i, ∀ z ∈ A.domain i, ∀ θ (u : ℂ), |(u ^ 2).im| < ε →
    A.chart i z = neck (θ, u) →
    ∀ v : Coord 4,
      (∀ w, mfderiv 𝓘(ℝ, Coord 4) (𝓡 4) (A.chart i) z v =
          mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℂ)) (𝓡 4) neck (θ, u) (w, (0 : ℂ)) →
        mfderiv 𝓘(ℝ, Coord 4) (𝓡 4) (A.chart i) z
            (WithLp.toLp 2 ((J.toFun i z).mulVec fun μ => v μ)) =
          mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℂ)) (𝓡 4) neck (θ, u) (j θ w, (0 : ℂ))) ∧
      ∀ c : ℂ, mfderiv 𝓘(ℝ, Coord 4) (𝓡 4) (A.chart i) z v =
          mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℂ)) (𝓡 4) neck (θ, u) ((0, 0), c) →
        mfderiv 𝓘(ℝ, Coord 4) (𝓡 4) (A.chart i) z
            (WithLp.toLp 2 ((J.toFun i z).mulVec fun μ => v μ)) =
          mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℂ)) (𝓡 4) neck (θ, u) ((0, 0), k u c)

/-- Off `T` and the singular set the structure `J` takes the direction of time of the first piece
`body` to a positive multiple of the field `ξ` of the slices; the factor may change from point to
point.  Where the metric is the product of those of the line and of the slice the factor is one: there
this says exactly that `J(∂/∂t) = ξ`, and it does not depend on the charts
(`FarTopology.Excision.TorusExcision.StandardCobordism.IsProductField.tfae_isCarriedAlong`). -/
def StandardCobordism.IsProductField.IsCarriedAlong {W Y : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {S₄ : Set W} {K : Set Y}
    {A : BifoldAtlas 4 (𝓡 4) W S₄} {g : BifoldMetric A} {A₃ : BifoldAtlas 3 (𝓡 3) Y K}
    {g₃ : BifoldMetric A₃} (body : ℝ × Y → W) (T : Set Y) (J : ComplexField g)
    (ξ : OrbifoldField g₃) : Prop :=
  ∀ i, ∀ z ∈ A.domain i, ∀ j, ∀ x ∈ A₃.domain j, ∀ t : ℝ,
    A₃.chart j x ∉ T → A₃.chart j x ∉ K →
    A.chart i z = body (t, A₃.chart j x) → ∀ v : Coord 4,
      mfderiv 𝓘(ℝ, Coord 4) (𝓡 4) (A.chart i) z v =
          mfderiv (ModelWithCorners.prod 𝓘(ℝ, ℝ) (𝓡 3)) (𝓡 4) body (t, A₃.chart j x)
            ((1 : ℝ), 0) →
        ∃ c > (0 : ℝ), mfderiv 𝓘(ℝ, Coord 4) (𝓡 4) (A.chart i) z
            (WithLp.toLp 2 ((J.toFun i z).mulVec fun μ => v μ)) =
          c • mfderiv (ModelWithCorners.prod 𝓘(ℝ, ℝ) (𝓡 3)) (𝓡 4) body (t, A₃.chart j x)
            ((0 : ℝ), mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (A₃.chart j) x (ξ.toFun j x))

/-- The almost complex structure `J` of the standard cobordism is the one of `a` continued along
the lines on the first piece and is a product near the core of the neck: one structure of the
torus over all these points of the plane, and one structure of the plane over all points of the
torus.  The metric of the cobordism may change along the lines, so `J` takes the direction of time to
a positive multiple of the field of `a`, which has length one in the metric of `Y`.

Every standard cobordism has one over metrics and fields of its two ends that fit:
`FarTopology.Excision.TorusExcision.StandardCobordism.exists_frame`.  Over one metric it has at most
one: `FarTopology.Excision.TorusExcision.StandardCobordism.IsProductField.toFun_eq`.  Over a
suitable metric it is the structure of `a` on the whole first piece, not only at the direction of
time: `FarTopology.Excision.TorusExcision.StandardCobordism.exists_isProductField_iff`.

See more: kronheimer-mrowka-unknot-detector p.70
Convention: product on `T × U` means: on a band `|Im u²| < ε` at the rays, standing for `U`, `J` is `j ⊕ k` with structures `j` of `T` and `k` of the plane; elsewhere on the first piece only `J(∂/∂t) = c ξ` with `c > 0` is asked, as the metric may change along the lines. -/
def StandardCobordism.IsProductField (S : D.StandardCobordism)
    {A : BifoldAtlas 4 (𝓡 4) S.W S.surface} {g : BifoldMetric A} (J : ComplexField g)
    (a : TwistedFloerData X (dualClasses D.tori)) : Prop :=
  IsProductField.IsCarriedAlong S.body D.tori J a.field ∧
  IsProductField.IsNearCore S.neck J

end TorusExcision

end FarTopology.Excision
