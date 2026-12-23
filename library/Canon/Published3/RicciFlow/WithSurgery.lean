/-
Ricci flows with surgery.
-/
import Canon.Published3.RicciFlow.CanonicalNeighbourhood
import Canon.Published3.RicciFlow.Noncollapsed
import Canon.Published3.RicciFlow.StandardSolution
import Canon.Riemannian.RicciFlow

/-!
# Ricci flow with surgery

A Ricci flow on a closed three-manifold can be stopped shortly before it becomes singular, changed
by a surgery, and continued on the new manifold. The part of the manifold that the surgery does not
touch is the same before and after it, with the same metric.

* `Published3.RicciFlow.Stage`: a closed three-manifold with a Ricci flow over a compact interval of
  times.
* `Published3.RicciFlow.Surgery P Q`: a surgery that leads from the stage `P` to the stage `Q`.
* `Published3.RicciFlow.WithSurgery P`: a Ricci flow with surgery, whose last stage is `P`.
* `Published3.RicciFlow.WithSurgery.IsUnscathed s F x`: the point `x` of the last stage can be
  followed back to the time `s`.
* `Published3.RicciFlow.WithSurgery.IsNewAt s F x`: it can be followed back to the surgery at the
  time `s`, which has created it.
* `Published3.RicciFlow.WithSurgery.IsPositionAt s F x y`: at the time `s` it was at the point `y`.
* `Published3.RicciFlow.WithSurgery.IsNoncollapsed F κ ρ`: the flow is noncollapsed.
* `Published3.RicciFlow.WithSurgery.IsStrongNeck F t ε K φ`: the map `φ` parametrises a strong neck,
  a neck that has existed for some time.
* `Published3.RicciFlow.WithSurgery.HasCanonicalNeighbourhoods F ε C r b`: before the time `b`,
  points of large scalar curvature have canonical neighbourhoods.
-/

open scoped Manifold ContDiff
open Bundle

namespace Published3.RicciFlow

set_option maxSynthPendingDepth 3

universe u

/-- A **stage** of a Ricci flow with surgery: a closed three-manifold with a Ricci flow on it over
the compact interval `[start, finish]` of times. The manifold may have several components, or none.

See more: standard notion (Kleiner and Lott, Notes on Perelman's papers, Definition 68.1)
Convention: the flow is smooth up to the end of the interval, as in the work of Bessières, Besson, Boileau, Maillot and Porti, where surgery is done before the curvature becomes infinite; the manifold need not be orientable; the metrics outside the interval have no meaning. -/
structure Stage where
  /-- The set of points of the manifold. -/
  carrier : Type u
  [topologicalSpace : TopologicalSpace carrier]
  [t2Space : T2Space carrier]
  [compactSpace : CompactSpace carrier]
  [chartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin 3)) carrier]
  [isManifold : IsManifold (𝓡 3) ∞ carrier]
  /-- The time at which the flow begins. -/
  start : ℝ
  /-- The time at which the flow ends. -/
  finish : ℝ
  /-- The metric at each time. -/
  metric : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : carrier => TangentSpace (𝓡 3) x)
  /-- The metrics are a Ricci flow. -/
  isRicciFlowOn : Riemannian.IsRicciFlowOn metric (Set.Icc start finish)

namespace Stage

variable (P : Stage.{u})

instance : TopologicalSpace P.carrier := P.topologicalSpace

instance : T2Space P.carrier := P.t2Space

instance : CompactSpace P.carrier := P.compactSpace

instance : ChartedSpace (EuclideanSpace ℝ (Fin 3)) P.carrier := P.chartedSpace

instance : IsManifold (𝓡 3) ∞ P.carrier := P.isManifold

end Stage

/-- A **surgery** that leads from the stage `P` to the stage `Q`, which begins when `P` ends. It
leaves an open part of the manifold `P` untouched, and this part is found again in the manifold `Q`,
with the same metric; the rest of `P` is removed, and the rest of `Q` is new.

See more: standard notion (Kleiner and Lott, Notes on Perelman's papers, Definition 68.1)
Convention: the source takes a compact submanifold with boundary for the surviving part, of which this is the interior; nothing is asked of the removed and the new part, and all of P may be removed. -/
structure Surgery (P Q : Stage.{u}) where
  /-- The surgery takes no time. -/
  finish_eq_start : P.finish = Q.start
  /-- The part that survives. -/
  kept : TopologicalSpace.Opens P.carrier
  /-- The position of the surviving part in the new manifold. -/
  embed : kept → Q.carrier
  /-- The surviving part is open in the new manifold. -/
  isOpenEmbedding_embed : Topology.IsOpenEmbedding embed
  /-- The surviving part has the same smooth structure. -/
  contMDiff_embed : ContMDiff (𝓡 3) (𝓡 3) ∞ embed
  /-- The surviving part has the same metric. -/
  inner_embed (x : kept) (v w : TangentSpace (𝓡 3) x) :
    (Q.metric Q.start).inner (embed x) (mfderiv (𝓡 3) (𝓡 3) embed x v)
        (mfderiv (𝓡 3) (𝓡 3) embed x w) =
      (P.metric P.finish).inner x (mfderiv (𝓡 3) (𝓡 3) Subtype.val x v)
        (mfderiv (𝓡 3) (𝓡 3) Subtype.val x w)

/-- A **Ricci flow with surgery** over a compact interval of times, with the last stage `P`: either
a single stage, or a Ricci flow with surgery together with a surgery at the end of its last stage
and one more stage.

See more: standard notion (Kleiner and Lott, Notes on Perelman's papers, Definition 68.1)
Convention: each flow is smooth up to and including the time of the next surgery, as with Bessières, Besson, Boileau, Maillot and Porti; in the source it may become singular there. The interval of times is compact, with finitely many surgeries; a flow for all times is an increasing sequence of such flows. -/
inductive WithSurgery : Stage.{u} → Type (u + 1)
  /-- A Ricci flow without surgery. -/
  | smooth (P : Stage.{u}) : WithSurgery P
  /-- A Ricci flow with surgery that is continued by a surgery and one more stage. -/
  | surgery {P Q : Stage.{u}} (F : WithSurgery P) (S : Surgery P Q) : WithSurgery Q

namespace WithSurgery

open _root_.Riemannian (ball curvatureNorm volumeMeasure)
open Published3.Riemannian (gradientNormSqAt scalarCurvatureAt)

/-- The Ricci flows with surgery of which `F` is a continuation: first `F` itself, then the flow
before the last surgery, and so on, back to the first stage. Their last stages are the stages of
`F`. -/
def parts : {P : Stage.{u}} → WithSurgery P → List (Σ Q : Stage.{u}, WithSurgery Q)
  | P, F@(smooth _) => [⟨P, F⟩]
  | P, F@(surgery G _) => ⟨P, F⟩ :: G.parts

/-- The point `x` of the last stage is **unscathed** back to the time `s`: it can be followed back
to the time `s` through all surgeries in between, each of which leaves it untouched.

See more: standard notion (Kleiner and Lott, Notes on Perelman's papers, Section 68)
Convention: a surgery at the time `s` itself does not count; the flow must have begun at the time `s`. For every `s` after the beginning of the last stage the condition holds, also after its end. -/
def IsUnscathed (s : ℝ) : {P : Stage.{u}} → WithSurgery P → P.carrier → Prop
  | P, smooth _, _ => P.start ≤ s
  | P, surgery F S, x => P.start ≤ s ∨ ∃ y, S.embed y = x ∧ F.IsUnscathed s y

/-- The point `x` of the last stage is **new at the time `s`**: it can be followed back to a
surgery at the time `s`, and lies there in the part that this surgery has created.

See more: standard notion (Morgan and Tian, Ricci Flow and the Poincaré Conjecture, Chapter 14)
Convention: the points of the first manifold are new at no time. -/
def IsNewAt (s : ℝ) : {P : Stage.{u}} → WithSurgery P → P.carrier → Prop
  | _, smooth _, _ => False
  | P, surgery F S, x =>
    (P.start = s ∧ x ∉ Set.range S.embed) ∨ ∃ y, S.embed y = x ∧ F.IsNewAt s y

/-- The point `y` of the stage `Q` is the **position at the time `s`** of the point `x` of the last
stage: `s` is a time of the stage `Q`, and `x` can be followed back to `y` through all surgeries in
between, each of which leaves it untouched.

See more: standard notion (Kleiner and Lott, Notes on Perelman's papers, Section 68)
Convention: a point that survives a surgery has two positions at the time of the surgery, one before and one after it, which the source identifies. -/
inductive IsPositionAt (s : ℝ) :
    {P Q : Stage.{u}} → WithSurgery P → P.carrier → Q.carrier → Prop
  /-- The position in the last stage. -/
  | last {P : Stage.{u}} {F : WithSurgery P} {x : P.carrier} (hs : s ∈ Set.Icc P.start P.finish) :
    IsPositionAt s F x x
  /-- The position before the last surgery. -/
  | earlier {P Q R : Stage.{u}} {F : WithSurgery P} {S : Surgery P Q} {x : S.kept} {y : R.carrier}
    (h : IsPositionAt s F (x : P.carrier) y) : IsPositionAt s (surgery F S) (S.embed x) y

/-- The Ricci flow with surgery is **`κ`-noncollapsed** on the scale `ρ`. Let `x` be a point at the
time `t`, and `0 < r ≤ ρ`. Suppose that the parabolic neighbourhood `P(x, t, r, -r²)` is unscathed,
which means that the ball of radius `r` about `x` at the time `t` can be followed back to the time
`t - r²`, and that `|Rm| ≤ r⁻²` on it, at all times from `t - r²` to `t`. Then this ball has at the
time `t` a volume of at least `κ r³`.

See more: standard notion (Perelman, The entropy formula for the Ricci flow and its geometric applications, Definition 4.2 and Section 8.1)
Convention: |Rm| is the norm that the metric induces on tensors; at the time of a surgery the metrics before and after it both count; balls of radius ρ itself are included. -/
def IsNoncollapsed {P : Stage.{u}} (F : WithSurgery P) (κ ρ : ℝ) : Prop :=
  ∀ G ∈ F.parts, ∀ t ∈ Set.Icc G.1.start G.1.finish, ∀ (x : G.1.carrier) (r : ℝ), 0 < r → r ≤ ρ →
    (∀ s ∈ Set.Icc (t - r ^ 2) t, ∀ y ∈ ball (G.1.metric t) x r,
      ∃ (Q : Stage.{u}) (z : Q.carrier), G.2.IsPositionAt s y z ∧
        curvatureNorm (Q.metric s) z ≤ (r ^ 2)⁻¹) →
      letI : MeasurableSpace G.1.carrier := borel _
      haveI : BorelSpace G.1.carrier := ⟨rfl⟩
      ENNReal.ofReal (κ * r ^ 3) ≤ volumeMeasure (G.1.metric t) (ball (G.1.metric t) x r)

/-- The map `φ` parametrises a **strong `ε`-neck** of the Ricci flow with surgery at the time `t` of
its last stage, at the curvature scale `K`. It parametrises an `ε`-neck of the metric at this time,
and this neck can be followed back to the time `t - 1/K`. For `-1 ≤ s ≤ 0` the metric at the time
`t + s/K`, multiplied by `K`, is `ε`-close there to the shrinking round cylinder, whose scalar
curvature is `1/(1 - s)`, together with its derivatives of order `k ≤ 1/ε`.

See more: standard notion (Morgan and Tian, Ricci Flow and the Poincaré Conjecture, Chapter 9)
Convention: the scale is free, theirs is the scalar curvature at the centre, and they leave out the time t - 1/K itself; sources leave the norm on the derivatives open, here it is that of Published3.RicciFlow.IsNeck, for derivatives in the directions of the manifold. -/
structure IsStrongNeck {P : Stage.{u}} (F : WithSurgery P) (t ε K : ℝ)
    (φ : EuclideanSpace ℝ (Fin 3) → P.carrier) : Prop extends IsNeck (P.metric t) ε K φ where
  /-- The time belongs to the last stage. -/
  mem_Icc : t ∈ Set.Icc P.start P.finish
  /-- Over the time `1/K` before it the rescaled metric is close to the shrinking cylinder. -/
  close_past : ∀ s ∈ Set.Icc (-1 : ℝ) 0,
    ∃ (Q : Stage.{u}) (ψ : EuclideanSpace ℝ (Fin 3) → Q.carrier),
      (∀ y ∈ standardNeck ε, F.IsPositionAt (t + s / K) (φ y) (ψ y)) ∧
      ∀ y ∈ standardNeck ε, ∀ k : ℕ, k ≤ 1 / ε → ‖y‖ ^ (k + 2) *
        ‖iteratedFDeriv ℝ k (fun z => K • Riemannian.pullbackMetric (Q.metric (t + s / K)) ψ z -
          shrinkingCylinder s z) y‖ ≤ ε

/-- The Ricci flow with surgery satisfies, before the time `b`, the **canonical neighbourhood
assumption** with the parameters `ε` and `C` on the scale `r`. At each time before `b`, every point
of scalar curvature `R ≥ r⁻²` is the centre of a strong `ε`-neck, or lies in the core of an
`(ε, C)`-cap, or its component is a `C`-component or `ε`-round. Moreover `|∇R| ≤ C R^{3/2}` and
`|∂R/∂t| ≤ C R²` at this point, with the one-sided derivative when a stage begins or ends.

See more: standard notion (Perelman, Ricci flow with surgery on three-manifolds, Section 4 ; Morgan and Tian, Ricci Flow and the Poincaré Conjecture, Chapters 9 and 15)
Convention: the curvature scale of a neck is free, as with Perelman, while Morgan and Tian take the scalar curvature at its centre; at the time of a surgery the metrics before and after it both count; the scale is positive in the sources, at r = 0 the threshold r⁻² reads 0. -/
def HasCanonicalNeighbourhoods {P : Stage.{u}} (F : WithSurgery P) (ε C r b : ℝ) : Prop :=
  ∀ G ∈ F.parts, ∀ t ∈ Set.Icc G.1.start G.1.finish, t < b → ∀ x : G.1.carrier,
    (r ^ 2)⁻¹ ≤ scalarCurvatureAt (G.1.metric t) x →
      ((∃ K φ, G.2.IsStrongNeck t ε K φ ∧ ∃ y, ‖y‖ = 1 ∧ φ y = x) ∨
        IsCapPoint (G.1.metric t) ε C x ∨ IsPositiveComponentPoint (G.1.metric t) C x ∨
          IsRoundComponentPoint (G.1.metric t) ε x) ∧
      gradientNormSqAt (G.1.metric t) (scalarCurvatureAt (G.1.metric t)) x ≤
        C ^ 2 * scalarCurvatureAt (G.1.metric t) x ^ 3 ∧
      |derivWithin (fun s => scalarCurvatureAt (G.1.metric s) x) (Set.Icc G.1.start G.1.finish) t| ≤
        C * scalarCurvatureAt (G.1.metric t) x ^ 2

end WithSurgery

end Published3.RicciFlow
