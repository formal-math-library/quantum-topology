/-
Decomposing surfaces in sutured manifolds, decompositions, and outer Spin^c structures.
-/
import Canon.Sutured.Spinc

/-!
# Surface decompositions

A decomposing surface is an oriented properly embedded surface whose boundary meets the annuli
only in crossing arcs and in circles homologous to the sutures.  It is given here with a product
neighbourhood, whose coordinate increases along the positive normal.  Cutting along it gives a
new sutured manifold.  A `Spin^c` structure is outer for the surface when one of its fields is
nowhere opposite to the positive normal.

## Main definitions

* `Sutured.DecomposingSurface γ`: a decomposing surface of `(M, γ)`.
* `Sutured.DecomposingSurface.IsNice`: every component has boundary and the closed curves in
  `R(γ)` are parallel and boundary-coherent.
* `Sutured.DecomposingSurface.IsDecomposition S γ'`: `(M', γ')` is the decomposition along `S`.
* `Sutured.DecomposingSurface.IsOuter S s`: `s` lies in the set `O_S`.
-/

open scoped Manifold ContDiff
open Set Topology

noncomputable section

namespace Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}

/-- The subset `C` of the product neighbourhood's middle is a circle in the annulus `i` that is
essential there and has the positive side of the surface, whose neighbourhood is `c`, towards the
top edge: so it is homologous to the oriented suture. -/
def IsSutureLikeCircle (γ : SuturedManifold o) {S : Type} (c : S × ℝ → M) (i : Fin γ.numAnnuli)
    (C : Set M) : Prop :=
  let A := γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1}
  Nonempty (C ≃ₜ Circle) ∧
    (∀ z z', γ.collar i (z', -1) ∉ connectedComponentIn (A \ C) (γ.collar i (z, 1))) ∧
    ∀ (x : S) (z : Circle), c (x, 0) ∈ C → ∃ ε > 0, ∀ t ∈ Ioo (0 : ℝ) ε,
      c (x, t) ∈ connectedComponentIn (A \ C) (γ.collar i (z, 1))

/-- The subset `C` of the annulus `i` is an arc that runs from the bottom edge to the top edge, so
does not separate the annulus, and meets the suture in exactly one point. -/
def IsCrossingArc (γ : SuturedManifold o) (i : Fin γ.numAnnuli) (C : Set M) : Prop :=
  (∃ (h : unitInterval ≃ₜ ↥C) (z z' : Circle),
      (h 0 : M) = γ.collar i (z, -1) ∧ (h 1 : M) = γ.collar i (z', 1)) ∧
    ∃! z : Circle, γ.suture i z ∈ C

/-- The side `σ` of the middle of the product neighbourhood `c` along `C` lies in `U`: the positive
side for `σ = 1`, the negative one for `σ = -1`. -/
def PointsInto {S N : Type*} (c : S × ℝ → N) (C U : Set N) (σ : ℤˣ) : Prop :=
  ∀ x, c (x, 0) ∈ C → ∃ ε > 0, ∀ t ∈ Ioo (0 : ℝ) ε, c (x, ((σ : ℤ) : ℝ) * t) ∈ U

/-- The two boundary curves `C`, `C'` of `A` are cooriented by `c` in parallel: the positive side
lies in `A` along exactly one of them. -/
def AreCoorientedInParallel {S N : Type*} (c : S × ℝ → N) (C C' A : Set N) : Prop :=
  (PointsInto c C A 1 ∧ PointsInto c C' A (-1)) ∨ (PointsInto c C A (-1) ∧ PointsInto c C' A 1)

/-- The middle of the product neighbourhood `c` meets the union `T` of tori in circles that do not
separate their tori, so are homotopically nontrivial, and any two of them in one torus are
cooriented in parallel across the pieces between them, so represent the same homology class. -/
def HasParallelToralTrace {S X : Type*} [TopologicalSpace X] (T : Set X) (c : S × ℝ → X) : Prop :=
  let F := c '' {p | p.2 = 0} ∩ T
  ∀ y ∈ F, Nonempty (connectedComponentIn F y ≃ₜ Circle) ∧
    IsPreconnected (connectedComponentIn T y \ connectedComponentIn F y) ∧
    ∀ y' ∈ F, connectedComponentIn T y' = connectedComponentIn T y →
      connectedComponentIn F y' ≠ connectedComponentIn F y →
        ∀ z ∈ connectedComponentIn T y \ (connectedComponentIn F y ∪ connectedComponentIn F y'),
          AreCoorientedInParallel c (connectedComponentIn F y) (connectedComponentIn F y')
            (connectedComponentIn (connectedComponentIn T y \
              (connectedComponentIn F y ∪ connectedComponentIn F y')) z)

/-- The map `tube` of `S × ℝ` to `M` is a product neighbourhood of a decomposing surface of
`(M, γ)`: a smooth open embedding with bijective differential that meets the boundary over the
boundary of `S`; for `|t| ≤ 1` its fibres over the boundary of `S` stay in `R₊`, in `R₋` or in
the annuli, whichever contain their middle points, and avoid those that do not; its middle consists,
in each annulus, of arcs from edge to edge that meet the suture once and of circles homologous to
the suture, and in each torus of nontrivial circles of one homology class. -/
def IsDecomposingTube (γ : SuturedManifold o) {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] (tube : S × ℝ → M) : Prop :=
  ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ tube ∧ IsOpenEmbedding tube ∧
    (∀ p, Function.Bijective (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) tube p)) ∧
    (∀ p : S × ℝ, tube p ∈ (𝓡∂ 3).boundary M ↔ p.1 ∈ (𝓡∂ 2).boundary S) ∧
    HasParallelToralTrace γ.tori tube ∧
    (∀ x ∈ (𝓡∂ 2).boundary S, ∀ t ∈ Icc (-1 : ℝ) 1,
      (tube (x, t) ∈ γ.rPlus ↔ tube (x, 0) ∈ γ.rPlus) ∧
        (tube (x, t) ∈ γ.rMinus ↔ tube (x, 0) ∈ γ.rMinus) ∧
        (tube (x, t) ∈ γ.annuli ↔ tube (x, 0) ∈ γ.annuli)) ∧
    ∀ (i : Fin γ.numAnnuli),
      ∀ y ∈ tube '' {p | p.2 = 0} ∩ γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1},
        IsCrossingArc γ i (connectedComponentIn
            (tube '' {p | p.2 = 0} ∩ γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) y) ∨
          IsSutureLikeCircle γ tube i (connectedComponentIn
            (tube '' {p | p.2 = 0} ∩ γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) y)

/-- The tangent vectors to `S × ℝ` that cross `S × {0}` in the positive direction. -/
def positiveSide : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  {a | 0 < a.2}

/-- A *decomposing surface* of the sutured manifold `(M, γ)`: a compact surface `Surface` with
boundary, properly embedded in `M` with the orientation given by its positive normal, such that
every component of its intersection with an annulus is either an arc that runs from one edge of
the annulus to the other and meets the suture in exactly one point, or a circle homologous in the
annulus to the oriented suture, and every component of its intersection with a torus is a
homotopically nontrivial circle, homologous there to any other one in the same torus.

The embedding comes with a product neighbourhood `tube` on which the second coordinate increases
along the positive normal; the surface is the image of `Surface × {0}`, and it meets the boundary
of `M` transversally, exactly in the image of its own boundary.  Up to width one the fibres over
that boundary respect `R₊`, `R₋` and the annuli, so that `Surface × [-1, 1]` is a regular
neighbourhood of the surface in the sutured manifold.

See more: juhasz-floer-homology-surface p.4
Convention: smooth, neat and transverse to the edges of the annuli, as in general position, the orientation recorded by a product neighbourhood that respects them; for disjoint circles on a torus, homologous is given by parallel coorientations. -/
structure DecomposingSurface (γ : SuturedManifold o) where
  /-- The surface. -/
  Surface : Type
  [topology : TopologicalSpace Surface]
  [chartedSpace : ChartedSpace (EuclideanHalfSpace 2) Surface]
  [isManifold : IsManifold (𝓡∂ 2) ∞ Surface]
  [compactSpace : CompactSpace Surface]
  /-- The product neighbourhood. -/
  tube : Surface × ℝ → M
  /-- It is the product neighbourhood of a decomposing surface. -/
  isDecomposingTube : IsDecomposingTube γ tube

namespace DecomposingSurface

variable {γ : SuturedManifold o} (S : DecomposingSurface γ)

instance : TopologicalSpace S.Surface := S.topology

instance : ChartedSpace (EuclideanHalfSpace 2) S.Surface := S.chartedSpace

instance : IsManifold (𝓡∂ 2) ∞ S.Surface := S.isManifold

instance : CompactSpace S.Surface := S.compactSpace

/-- The surface as a subset of `M`. -/
def carrier : Set M :=
  S.tube '' {p | p.2 = 0}

/-- The circle `C` in the component `V` of `R(γ)` is boundary-coherent: if a component `U` of
`V ∖ C` misses the boundary of `R(γ)`, so that `C` is null homologous with interior `U`, then `C`
has the orientation of the boundary of `U`, that is, the positive normal of the surface points
into `U` in `R₊` and away from it in `R₋`. -/
def IsBoundaryCoherent (V C : Set M) : Prop :=
  (V ∩ γ.annuli).Nonempty → ∀ y ∈ V \ C, Disjoint (connectedComponentIn (V \ C) y) γ.annuli →
    PointsInto S.tube C (connectedComponentIn (V \ C) y) (open Classical in
      if y ∈ γ.rPlus then 1 else -1)

/-- The circles `C` and `C'` in `V` are parallel with parallel orientations: they bound an annulus
in `V` into which the positive normal of the surface points along exactly one of them. -/
def AreParallel (V C C' : Set M) : Prop :=
  ∃ e : C(Circle × unitInterval, M), IsEmbedding e ∧ range e ⊆ V ∧
    e '' {p | p.2 = 0} = C ∧ e '' {p | p.2 = 1} = C' ∧
      AreCoorientedInParallel S.tube C C' (range e)

/-- The decomposing surface is *nice*: each of its components has non-empty boundary, and in
every component `V` of `R(γ)` the closed components of its trace are parallel oriented
boundary-coherent circles.

See more: juhasz-floer-homology-surface p.2
Convention: transversality of the surface to the boundary of M is part of being a decomposing surface; boundary-coherence is for V with boundary (in A(γ)), where a closed curve is null homologous exactly when it cuts off a piece missing ∂V; a closed V, absent in balanced manifolds, puts no coherence condition. -/
def IsNice : Prop :=
  (∀ x : S.Surface, (connectedComponent x ∩ (𝓡∂ 2).boundary S.Surface).Nonempty) ∧
    ∀ v ∈ γ.surfaceR, ∀ y ∈ S.carrier ∩ connectedComponentIn γ.surfaceR v,
      Nonempty (connectedComponentIn (S.carrier ∩ connectedComponentIn γ.surfaceR v) y ≃ₜ Circle) →
      S.IsBoundaryCoherent (connectedComponentIn γ.surfaceR v)
          (connectedComponentIn (S.carrier ∩ connectedComponentIn γ.surfaceR v) y) ∧
        ∀ y' ∈ S.carrier ∩ connectedComponentIn γ.surfaceR v,
          Nonempty
              (connectedComponentIn (S.carrier ∩ connectedComponentIn γ.surfaceR v) y' ≃ₜ Circle) →
          connectedComponentIn (S.carrier ∩ connectedComponentIn γ.surfaceR v) y ≠
              connectedComponentIn (S.carrier ∩ connectedComponentIn γ.surfaceR v) y' →
            S.AreParallel (connectedComponentIn γ.surfaceR v)
              (connectedComponentIn (S.carrier ∩ connectedComponentIn γ.surfaceR v) y)
              (connectedComponentIn (S.carrier ∩ connectedComponentIn γ.surfaceR v) y')

/-- The manifold `M` cut along the surface: the complement of the open product neighbourhood of
width one. -/
def cut : Set M :=
  (S.tube '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ

/-- The copy of the surface in the frontier of the cut manifold whose positive normal points out
of it, for `σ = 1`, or into it, for `σ = -1`. -/
def side (σ : ℤˣ) : Set M :=
  S.tube '' {p | p.2 = -((σ : ℤ) : ℝ)}

variable {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace 3) M']
  [IsManifold (𝓡∂ 3) ∞ M'] [CompactSpace M'] [T2Space M'] {o' : Manifold.Orientation (𝓡∂ 3) M'}

/-- The sutured manifold `(M', γ')` is the *decomposition* of `(M, γ)` along the surface `S`:
`M'` is, with its orientation, `M` without the open product neighbourhood of `S`.  The annuli and
tori of `γ'` together are what is left of those of `γ` and a band about the curves in which the
positive copy of `S` meets `R₋` and the negative copy meets `R₊`, the band meeting the annuli only
over points of those curves there; so a torus missed by `S` stays a torus and one met by `S` is
cut into annuli.  `R₊(γ')` consists of `R₊` and the positive copy outside them, `R₋(γ')` of `R₋`
and the negative copy.

See more: juhasz-floer-homology-surface p.4
Convention: corners are rounded, so M' is identified with the cut manifold by a homeomorphism that is smooth, with bijective differential and orientation preserving, in the interior; the regular neighbourhood of the curves is any product band about them in the boundary avoiding the annuli away from their ends. -/
def IsDecomposition (γ' : SuturedManifold o') : Prop :=
  ∃ h : M' → M, IsEmbedding h ∧ range h = S.cut ∧
    ContMDiffOn (𝓡∂ 3) (𝓡∂ 3) ∞ h ((𝓡∂ 3).interior M') ∧
    (∀ p ∈ (𝓡∂ 3).interior M', ∀ v, IsPositiveFrame o' p v →
      IsPositiveFrame o (h p) fun k => mfderiv (𝓡∂ 3) (𝓡∂ 3) h p (v k)) ∧
    ∃ d : ↥((S.side 1 ∩ γ.rMinus) ∪ (S.side (-1) ∩ γ.rPlus)) × Icc (-1 : ℝ) 1 → M,
      IsEmbedding d ∧ (∀ z, d (z, ⟨0, by norm_num⟩) = z) ∧
      (∀ a, d a ∈ γ.annuli → (a.1 : M) ∈ γ.annuli) ∧
      range d ⊆ h '' (𝓡∂ 3).boundary M' ∧
      h '' (γ'.annuli ∪ γ'.tori) = ((γ.annuli ∪ γ.tori) ∩ S.cut) ∪ range d ∧
      h '' γ'.rPlus = closure
        (((γ.rPlus ∩ S.cut) ∪ S.side 1) \ (((γ.annuli ∪ γ.tori) ∩ S.cut) ∪ range d)) ∧
      h '' γ'.rMinus = closure
        (((γ.rMinus ∩ S.cut) ∪ S.side (-1)) \ (((γ.annuli ∪ γ.tori) ∩ S.cut) ∪ range d))

/-- The field `ν` along the surface is a positive normal: continuous, on the positive side of the
surface everywhere, tangent to the boundary of `M` along the curves of the surface in `R(γ)` off
the annuli, not pointing out of `M` along those in the annuli, and tangent to the edge where those
curves cross an edge of an annulus. -/
def IsPositiveNormal (ν : ∀ x : S.Surface, TangentSpace (𝓡∂ 3) (S.tube (x, 0))) : Prop :=
  Continuous (fun x => (⟨S.tube (x, 0), ν x⟩ : TangentBundle (𝓡∂ 3) M)) ∧
    (∀ x, ∃ a : TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (x, (0 : ℝ)),
      (show EuclideanSpace ℝ (Fin 2) × ℝ from a) ∈ positiveSide ∧
        mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) S.tube (x, 0) a = ν x) ∧
    ∀ x ∈ (𝓡∂ 2).boundary S.Surface,
      ¬ Manifold.IsOutwardPointing (𝓡∂ 3) (S.tube (x, 0)) (ν x) ∧
        (S.tube (x, 0) ∈ γ.surfaceR \ γ.annuli →
          ¬ Manifold.IsOutwardPointing (𝓡∂ 3) (S.tube (x, 0)) (-ν x)) ∧
        ∀ (i : Fin γ.numAnnuli) (z : Circle) (t : ℝ), t = 1 ∨ t = -1 →
          γ.collar i (z, t) = S.tube (x, 0) →
          ∃ c : ℝ, (show EuclideanSpace ℝ (Fin 3) from ν x) = c • (show EuclideanSpace ℝ (Fin 3) from
            mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => γ.collar i (z * Circle.exp s, t)) 0 (1 : ℝ))

/-- The `Spin^c` structure `s` is *outer* for the surface: it has a representing field that is
nowhere on the surface a negative multiple of a positive normal.  These structures form `O_S`.

See more: juhasz-floer-homology-surface p.1 ; juhasz-floer-homology-surface p.9
Convention: for decomposing surfaces, as on p.10 (on others it would depend on the tilt), balanced or not; for the unit normal of some metric, a positive normal: any positive transverse field tangent to ∂M on ∂S in R(γ), to the edges where ∂S crosses them, not outward in the annuli, a convex family. -/
def IsOuter (s : γ.Spinc) : Prop :=
  ∃ (v : ∀ p : M, TangentSpace (𝓡∂ 3) p) (hv : γ.IsBoundaryCompatible v),
    SuturedManifold.Spinc.mk γ v hv = s ∧
      ∃ ν : ∀ x : S.Surface, TangentSpace (𝓡∂ 3) (S.tube (x, 0)), S.IsPositiveNormal ν ∧
        ∀ x : S.Surface, ¬ SuturedManifold.IsPositiveMultiple (v (S.tube (x, 0))) (-ν x)

end DecomposingSurface

end Sutured
