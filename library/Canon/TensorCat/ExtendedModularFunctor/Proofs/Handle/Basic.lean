/-
Cobordisms that add a handle where two circles of an extended surface are glued.
-/
import Canon.Bordism.ParametrizedGluing
import Canon.DGGPR.Proofs.Local.CubeFamily
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SmoothModel

/-!
# Handle cobordisms of gluings

When the circles `a` and `b` of an extended surface are glued, the capped surfaces bound together
a cylinder whose top discs at `a` and `b` are identified by `z ↦ -conj z`.  A handle cobordism is
a decorated cobordism with this space, given by a map `q` onto it from the cylinder over a smooth
model.  Its graph is the vertical ribbons at the other circles and one arc through the identified
discs, from `a` to `b`, on which an expression with one end below and one above is drawn.

The map is topological; it is regular only along the verticals and the arc, where the graph is
read through it.

## Main definitions

* `BordismPresentation.ModularFunctor.arcMap X a b q`: the coordinates about the arc.
* `BordismPresentation.ModularFunctor.arcChart X a b q r`: the column of the arc.
* `BordismPresentation.ModularFunctor.IsHandle G X Y l E W`: `W` is a handle cobordism of `G`.
-/

open scoped Manifold ContDiff
open BordismB BordismB.ParametrizedSurface CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning
open RibbonGraphB Metric Set

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

variable {S : ParametrizedSurface}

/-- The reflection by which the discs of two glued circles correspond. -/
def seamReflection (z : ℂ) : ℂ :=
  -starRingEnd ℂ z

variable {Z : Type} (X : SmoothModel S) (a b : S.index) (q : X.surface.carrier × ℝ → Z)

/-- The coordinates about the arc: `(z, u)` lies over the disc of `a` at the height `u` for
`u ≤ 1`, and over the reflected point of the disc of `b` at the height `2 - u` afterwards. -/
def arcMap (p : ℂ × ℝ) : Z :=
  if p.2 ≤ 1 then q (X.disc a p.1, p.2) else q (X.disc b (seamReflection p.1), 2 - p.2)

/-- The place in arc coordinates of a point of the column: the axis goes to the arc between the
heights `1/4` and `7/4`, the framing direction to `-i`. -/
def arcPlace (r : ℝ) (p : ℝ × ℝ × ℝ) : ℂ × ℝ :=
  ((r / 4 : ℝ) * (-Complex.I) * ((p.1 - 1 / 2 : ℝ) + (p.2.1 - 1 / 2 : ℝ) * Complex.I),
    1 + (p.2.2 - 1 / 2) / 2)

/-- The chart of the column of the arc. -/
def arcChart (r : ℝ) : ℝ × ℝ × ℝ → Z :=
  arcMap X a b q ∘ arcPlace r

variable {C : Type u} [Category.{v} C]

/-- The vertical ribbons over the marked points `M` at the heights in `H`, read by `j`. -/
def verticalPart {F : ClosedOrientedManifold 2} (M : Set (MarkedPoint C F)) (H : Set ℝ)
    {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (2 + 1)) W]
    (j : ℝ → F.carrier → W) : BordismFigure C W :=
  ({z | ∃ p ∈ M, ∃ t ∈ H, ∃ c > (0 : ℝ), ∃ d > (0 : ℝ), ∃ e : ℝ,
    z = ⟨j t p.pt,
      (c * if p.positive then 1 else -1) •
        mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => j s p.pt) t 1,
      d • mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (j t) p.pt p.vec +
        e • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => j s p.pt) t 1,
      p.colour⟩}, ∅)

variable [MonoidalCategory C] [RightRigidCategory C]

/-- The figure of a handle cobordism read through `q`: the verticals at the circles in `K`, the
short verticals at the feet `a`, `b` of the arc and the expression `E` in the column between. -/
def handleFigure {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (2 + 1)) W]
    (q : X.surface.carrier × ℝ → W) (K : Set S.index) (l : S.index → C) (r : ℝ)
    {V V' : C} (E : RibbonDiagramB C (.of (V, true)) (.of (V', false))) : BordismFigure C W :=
  verticalPart ((fun i => X.mark i (l i)) '' K) (Ioo 0 1) (fun t x => q (x, t)) ⊔
    verticalPart {X.mark a V, X.mark b V'} (Ioc 0 (1 / 4)) (fun t x => q (x, t)) ⊔
      Figure.image (𝓡∂ (2 + 1)) (arcChart X a b q r) (columnFigure E)

/-- The points `x` and `y` lie in the closed discs of `a` and `b` and correspond. -/
def CapPair (x y : X.surface.carrier) : Prop :=
  ∃ z ∈ closedBall (0 : ℂ) 1, x = X.disc a z ∧ y = X.disc b (seamReflection z)

variable {T : ParametrizedSurface} {a b}

/-- The map `q` with the radius `r` shows `B` as the space of a handle cobordism of the gluing
`G` between the models `X` and `Y`. -/
structure IsHandleMap (G : Gluing S a b T) (X : SmoothModel S) (Y : SmoothModel T)
    (B : BordismB X.surface Y.surface) (q : X.surface.carrier × ℝ → B.carrier) (r : ℝ) :
    Prop where
  /-- The radius is positive. -/
  radius_pos : 0 < r
  /-- The discs are smooth up to the radius. -/
  radius_le : r ≤ 1 / 2
  /-- The map is continuous on the cylinder. -/
  continuousOn : ContinuousOn q (univ ×ˢ Icc 0 1)
  /-- It is onto. -/
  surjOn : SurjOn q (univ ×ˢ Icc 0 1) univ
  /-- It identifies exactly the corresponding points of the top discs of the glued circles. -/
  eq_iff : ∀ p ∈ (univ : Set X.surface.carrier) ×ˢ Icc (0 : ℝ) 1,
    ∀ p' ∈ (univ : Set X.surface.carrier) ×ˢ Icc (0 : ℝ) 1,
      q p = q p' ↔ p = p' ∨ p.2 = 1 ∧ p'.2 = 1 ∧ (CapPair X a b p.1 p'.1 ∨ CapPair X a b p'.1 p.1)
  /-- The bottom is the incoming end. -/
  bottom : ∀ x, q (x, 0) = B.inEnd x
  /-- The top outside the open discs is the glued surface in the outgoing end. -/
  top_body : ∀ x ∈ S.body, q (X.homeo x, 1) = B.outEnd (Y.homeo (G.toFun x))
  /-- The top discs of the other circles are their discs in the outgoing end. -/
  top_disc : ∀ j, ∀ z ∈ closedBall (0 : ℂ) 1,
    q (X.disc (G.keep j) z, 1) = B.outEnd (Y.disc j z)
  /-- Near the marked points below the map is the incoming collar. -/
  eq_inCollar : ∃ δ > (0 : ℝ), ∀ i, ∀ z ∈ ball (0 : ℂ) r, ∀ t ∈ Ico 0 δ,
    q (X.disc i z, t) = B.inCollar (Manifold.halfLineMk t, X.disc i z)
  /-- Near the marked points above the map is the outgoing collar. -/
  eq_outCollar : ∃ δ > (0 : ℝ), ∀ j, ∀ z ∈ ball (0 : ℂ) r, ∀ t ∈ Ico 0 δ,
    q (X.disc (G.keep j) z, 1 - t) = B.outCollar (Manifold.halfLineMk t, Y.disc j z)
  /-- The map is regular along the other verticals. -/
  regular_keep : ∀ j, ∀ p ∈ ball (0 : ℂ) r ×ˢ Ioo (0 : ℝ) 1,
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) ∞
      (fun p : ℂ × ℝ => q (X.disc (G.keep j) p.1, p.2)) p
  /-- The coordinates about the arc are regular. -/
  regular_arc : ∀ p ∈ ball (0 : ℂ) r ×ˢ Ioo (0 : ℝ) 2,
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) ∞ (arcMap X a b q) p

/-- `W` is a handle cobordism of the gluing `G` between the models `X` and `Y`, for labels `l` of
the glued surface, colours `V`, `V'` at the feet and the expression `E` on the arc, drawn at the
radius `1 / 4` (one radius for all, so that two handle cobordisms show columns of one width). -/
def IsHandle (G : Gluing S a b T) (X : SmoothModel S) (Y : SmoothModel T) {lS : S.index → C}
    {l : T.index → C} {V V' : C} (E : RibbonDiagramB C (.of (V, true)) (.of (V', false)))
    (W : DecoratedCobordism (X.decorate lS) (Y.decorate l)) : Prop :=
  lS a = V ∧ lS b = V' ∧ (∀ j, lS (G.keep j) = l j) ∧ W.weight = 0 ∧
    ∃ q : X.surface.carrier × ℝ → W.toBordismB.carrier,
      IsHandleMap G X Y W.toBordismB q (1 / 4) ∧
        W.graph.figure = handleFigure X a b q (range G.keep) lS (1 / 4) E

end BordismPresentation.ModularFunctor

end
