/-
The stated skein algebra of a marked surface for the group SL₃, by webs.
-/
import Canon.Skein.Stated.MarkedSurface
import Canon.Skein.Web.Kuperberg

/-!
# The SL₃ stated skein algebra

V. Higgins (*Triangular decomposition of SL₃ skein algebras*) attaches to a marked surface an
algebra spanned by Kuperberg's webs of type A2 whose ends lie on the boundary edges and carry one
of three states.  The product puts one web on top of another.  The relations change a web inside a
disc, as in `Kuperberg.a2Relations`, or inside a half-disc at a boundary edge.

The parameter `t` is Higgins' `q^(1/3)`.  A positive crossing is `t²` times the web without it plus
`t⁻¹` times the web with two vertices, so removing a positive kink multiplies a web by `t⁸`, and a
trivial circle is `t⁶ + 1 + t⁻⁶`.  Kuperberg's relations, in the form in which
`Kuperberg.a2Relations` has them, use the inverse parameter at a crossing and are symmetric in the
parameter elsewhere; so they occur here with `t⁻¹`.  Only this choice agrees with the relations at
the boundary: with it the products of the values of the two halves of a circle, which is cut along
an arc, add up to the value of the circle when all states are summed over.

## Main definitions

* `ArcMarkedSurface.StatedA2Web`: webs with stated ends, and the order of the ends on an edge.
* `ArcMarkedSurface.StatedA2Web.Isotopic`, `ArcMarkedSurface.StatedA2Web.IsStacking`: isotopy and
  the product picture.
* `ArcMarkedSurface.IsPositiveHalfDisc`: the half-discs in which a web is changed at an edge.
* `Kuperberg.interiorParameter`: the parameter of the relations inside the surface.
* `Kuperberg.IsSLThreeStatedSkeinMap`: maps from stated webs to an algebra that obey the relations.
* `Kuperberg.SLThreeStatedSkeinAlgebra`: the universal one.

## See more

* V. Higgins, *Triangular decomposition of SL₃ skein algebras*
* G. Kuperberg, *Spiders for rank 2 Lie algebras*
-/

noncomputable section

open Set Metric
open scoped Manifold ContDiff

universe v

namespace ArcMarkedSurface

open LabeledManifoldGraph LabeledManifoldGraph.WithCrossings

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- The three states `0`, `1`, `2` stand for the values `-1`, `0`, `1`. -/
def stateValue (i : Fin 3) : ℤ := (i : ℤ) - 1

/-- A stated web of the marked surface: an A2-web whose ends lie inside the boundary edges, with a
state at each end and an order of the ends on each edge.  The order is given by heights; only the
order of the heights of ends on one edge matters.  Signs, states and heights of other points play
no role. -/
structure StatedA2Web (S : ArcMarkedSurface 𝓝 F) where
  /-- The ends of the web on the boundary. -/
  ends : Finset F
  ends_mem : ∀ x ∈ ends, ∃ b, ∃ s : unitInterval, 0 < (s : ℝ) ∧ (s : ℝ) < 1 ∧ S.edge b s = x
  /-- The web enters the surface at an end of sign `1` and leaves it at an end of sign `-1`. -/
  sign : F → SignType
  /-- The web itself. -/
  web : Subtype (IsA2Web (I := 𝓝) (ends : Set F) sign)
  /-- The states of the ends. -/
  state : F → Fin 3
  /-- The heights of the ends. -/
  height : F → ℝ
  height_injOn : ∀ b, InjOn height (↑ends ∩ range (S.edge b))

variable {S : ArcMarkedSurface 𝓝 F}

/-- Two stated webs are isotopic: an isotopy of the surface, which preserves every boundary edge
and fixes the boundary outside the edges, carries the one to the other, with directions, upper
strands at crossings, signs, states and the order of the ends on each edge.  The ends may slide
along their edges. -/
def StatedA2Web.Isotopic (W W' : S.StatedA2Web) : Prop :=
  let D := W.web.1; let D' := W'.web.1
  ∃ h : unitInterval → F ≃ₜ F, Continuous (fun p : unitInterval × F ↦ h p.1 p.2) ∧
    h 0 = Homeomorph.refl F ∧ (∀ t, ∀ x ∈ 𝓝.boundary F \ ⋃ b, range (S.edge b), h t x = x) ∧
    (∀ t b, h t '' range (S.edge b) = range (S.edge b)) ∧ h 1 '' D.V = D'.V ∧ h 1 '' D.X = D'.X ∧
    ∃ (σ : Fin D.nE ⊕ Fin D.nC ≃ Fin D'.nE ⊕ Fin D'.nC) (rev : Fin D.nE ⊕ Fin D.nC → Bool),
      (∀ c, ∃ φ : ℝ → ℝ,
        (if rev c then StrictAntiOn φ (D.dom c) else StrictMonoOn φ (D.dom c)) ∧
          φ '' D.dom c = D'.dom (σ c) ∧ ∀ s ∈ D.dom c, h 1 (D.path c s) = D'.path (σ c) (φ s)) ∧
      (∀ c b, D'.label (σ c) (b ^^ rev c) = D.label c b) ∧
      (∀ i j b, σ (.inl i) = .inl j → D.endPt (i, b) ∈ D.X →
        D'.over (j, b ^^ rev (.inl i)) = D.over (i, b)) ∧
      h 1 '' ↑W.ends = ↑W'.ends ∧
      (∀ x ∈ W.ends, W'.sign (h 1 x) = W.sign x ∧ W'.state (h 1 x) = W.state x) ∧
      ∀ b, ∀ x ∈ ↑W.ends ∩ range (S.edge b), ∀ y ∈ ↑W.ends ∩ range (S.edge b),
        (W.height x < W.height y ↔ W'.height (h 1 x) < W'.height (h 1 y))

/-- The web `W` is the web `W₁` on top of `W₂`: away from each other the two have their own picture,
where they meet there is a crossing at which `W₁` is the upper strand, and on each edge the ends of
`W₁` are higher than those of `W₂`. -/
def StatedA2Web.IsStacking (W W₁ W₂ : S.StatedA2Web) : Prop :=
  let D := W.web.1; let D₁ := W₁.web.1; let D₂ := W₂.web.1
  AgreesOff D₂.support D₁.1 D.1 ∧ AgreesOff D₂.support D.1 D₁.1 ∧
    AgreesOff D₁.support D₂.1 D.1 ∧ AgreesOff D₁.support D.1 D₂.1 ∧
    D.X = D₁.X ∪ D₂.X ∪ (D₁.support ∩ D₂.support) ∧
    (∀ p, D.endPt p ∈ D₁.support ∩ D₂.support → (D.over p = true ↔
      ∀ᶠ s in nhdsWithin (if p.2 then 1 else 0) (Icc (0 : ℝ) 1), D.edge p.1 s ∈ D₁.support)) ∧
    (∀ x ∈ D₁.X, D.overRays x = D₁.overRays x) ∧ (∀ x ∈ D₂.X, D.overRays x = D₂.overRays x) ∧
    (W.ends : Set F) = ↑W₁.ends ∪ ↑W₂.ends ∧ Disjoint W₁.ends W₂.ends ∧
    (∀ x ∈ W₁.ends, W.sign x = W₁.sign x ∧ W.state x = W₁.state x) ∧
    (∀ x ∈ W₂.ends, W.sign x = W₂.sign x ∧ W.state x = W₂.state x) ∧
    ∀ b, (∀ x ∈ ↑W₁.ends ∩ range (S.edge b), ∀ y ∈ ↑W₂.ends ∩ range (S.edge b),
      W.height y < W.height x) ∧
    (∀ x ∈ ↑W₁.ends ∩ range (S.edge b), ∀ y ∈ ↑W₁.ends ∩ range (S.edge b),
      (W₁.height x < W₁.height y ↔ W.height x < W.height y)) ∧
    ∀ x ∈ ↑W₂.ends ∩ range (S.edge b), ∀ y ∈ ↑W₂.ends ∩ range (S.edge b),
      (W₂.height x < W₂.height y ↔ W.height x < W.height y)

/-- The closed upper half of the unit disc. -/
def halfDisc : Set ℂ := closedBall 0 1 ∩ {z | 0 ≤ z.im}

/-- The upper half of the open unit disc, with its points on the real axis. -/
def halfBall : Set ℂ := ball 0 1 ∩ {z | 0 ≤ z.im}

/-- The round part of the rim of the half-disc, without its two ends. -/
def halfRim : Set ℂ := sphere 0 1 ∩ {z | 0 < z.im}

variable [FiniteDimensional ℝ E] in
/-- The map `φ` embeds the half-disc smoothly in the surface, with the real axis on the edge `b` and
all else inside, as coordinates positive for the orientation `o`. -/
def IsPositiveHalfDisc (S : ArcMarkedSurface 𝓝 F) (o : ManifoldOrientation 𝓝 F) (b : S.Edge)
    (φ : ℂ → F) : Prop :=
  ContMDiffOn 𝓘(ℝ, ℂ) 𝓝 ∞ φ halfDisc ∧ InjOn φ halfDisc ∧
    (∀ z ∈ halfDisc, φ z ∈ 𝓝.boundary F ↔ z.im = 0) ∧
    (∀ z ∈ halfDisc, z.im = 0 → φ z ∈ range (S.edge b)) ∧
    ∀ z ∈ ball (0 : ℂ) 1, 0 < z.im → ∃ B : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E,
      B.orientation = o.toFun (φ z) ∧ ∀ i, B i = if (i : ℕ) = 0 then
        (mfderiv 𝓘(ℝ, ℂ) 𝓝 φ z (1 : ℂ) : E) else (mfderiv 𝓘(ℝ, ℂ) 𝓝 φ z Complex.I : E)

namespace StatedA2Web

/-- No vertex of the web is on the rim of the half-disc, and where the web meets the round part it
passes from the inside to the outside. -/
def IsHalfDiscLocal (φ : ℂ → F) (W : S.StatedA2Web) : Prop :=
  Disjoint W.web.1.V (φ '' (sphere 0 1 ∩ {z | 0 ≤ z.im})) ∧
    ∀ y ∈ W.web.1.support ∩ φ '' halfRim,
      y ∈ closure (W.web.1.support ∩ φ '' (ball 0 1 ∩ {z | 0 < z.im})) ∧
        y ∈ closure (W.web.1.support \ φ '' halfDisc)

/-- The stated webs `W` and `W'` differ only inside the half-disc. -/
def AgreeOffHalfDisc (φ : ℂ → F) (W W' : S.StatedA2Web) : Prop :=
  let D := W.web.1; let D' := W'.web.1; let U := φ '' halfBall
  W.IsHalfDiscLocal φ ∧ W'.IsHalfDiscLocal φ ∧ AgreesOff U D.1 D'.1 ∧ AgreesOff U D'.1 D.1 ∧
    D.X \ U = D'.X \ U ∧ (∀ x ∈ D.X \ φ '' halfDisc, D.overRays x = D'.overRays x) ∧
    (W.ends : Set F) \ U = ↑W'.ends \ U ∧ ∀ x ∈ (W.ends : Set F) \ U,
      W'.sign x = W.sign x ∧ W'.state x = W.state x ∧ W'.height x = W.height x

/-- In the half-disc the web has `v` vertices which are neither crossings nor ends, `x` crossings
and `e` ends, and it meets the round part of the rim in `r` points. -/
def HalfDiscCounts (φ : ℂ → F) (W : S.StatedA2Web) (v x : ℕ) (r : ℕ∞) (e : ℕ) : Prop :=
  let D := W.web.1; let K := φ '' halfDisc
  ((D.V ∩ K) \ (𝓝.boundary F ∪ D.X)).ncard = v ∧ (D.X ∩ K).ncard = x ∧
    (D.support ∩ φ '' halfRim).encard = r ∧ (↑W.ends ∩ K).ncard = e

/-- One strand joins the points `y` and `z` inside the half-disc. -/
def HalfDiscJoined (φ : ℂ → F) (W : S.StatedA2Web) (y z : F) : Prop :=
  ∃ a, W.web.1.Reaches (φ '' halfDisc) a y ∧ W.web.1.Reaches (φ '' halfDisc) a z

/-- The heights of the ends in the half-disc increase along the real axis. -/
def HeightsAlong (φ : ℂ → F) (W : S.StatedA2Web) : Prop :=
  ∀ s ∈ Ioo (-1 : ℝ) 1, ∀ s' ∈ Ioo (-1 : ℝ) 1, φ (s : ℂ) ∈ W.ends → φ (s' : ℂ) ∈ W.ends →
    s < s' → W.height (φ s) < W.height (φ s')

/-- In the half-disc `W` shows two strands that run to ends `x₁` and `x₂` without crossing.  In `W'`
they cross once and come to the other of the two points, with their signs, states and heights; the
strand with the higher end is the upper one. -/
def IsEndExchange (φ : ℂ → F) (W W' : S.StatedA2Web) : Prop :=
  let K := φ '' halfDisc; let R := φ '' halfRim
  W.AgreeOffHalfDisc φ W' ∧ W.HalfDiscCounts φ 0 0 2 2 ∧ W'.HalfDiscCounts φ 0 1 2 2 ∧
    LocalMove.RimReached W.web.1 K R ∧ LocalMove.RimReached W'.web.1 K R ∧
    ∃ x₁ ∈ ↑W.ends ∩ K, ∃ x₂ ∈ ↑W.ends ∩ K, x₁ ≠ x₂ ∧ ↑W'.ends ∩ K = ({x₁, x₂} : Set F) ∧
      ¬ W.HalfDiscJoined φ x₁ x₂ ∧
      (∀ y ∈ R, (W.HalfDiscJoined φ y x₁ ↔ W'.HalfDiscJoined φ y x₂) ∧
        (W.HalfDiscJoined φ y x₂ ↔ W'.HalfDiscJoined φ y x₁)) ∧
      W'.sign x₂ = W.sign x₁ ∧ W'.state x₂ = W.state x₁ ∧ W'.height x₂ = W.height x₁ ∧
      W'.sign x₁ = W.sign x₂ ∧ W'.state x₁ = W.state x₂ ∧ W'.height x₁ = W.height x₂ ∧
      (W.height x₁ < W.height x₂ → W'.web.1.Above K x₁ x₂) ∧
      (W.height x₂ < W.height x₁ → W'.web.1.Above K x₂ x₁)

/-- In the half-disc `W` shows one strand, which enters the surface at the end `x`.  In `W'` the
strand comes from a vertex with two further edges, which leave the surface at ends `y` and `z` next
to each other; the states of `y` and `z` are the two, in increasing order, whose values add up to
that of `x`. -/
def IsBadEndSplitting (φ : ℂ → F) (W W' : S.StatedA2Web) (x : F) : Prop :=
  let K := φ '' halfDisc
  W.AgreeOffHalfDisc φ W' ∧ W.HalfDiscCounts φ 0 0 1 1 ∧ IsConnected (W.web.1.support ∩ K) ∧
    x ∈ ↑W.ends ∩ K ∧ W.sign x = 1 ∧
    W'.HalfDiscCounts φ 1 0 1 2 ∧ IsConnected (W'.web.1.support ∩ K) ∧ W'.HeightsAlong φ ∧
    ∃ y ∈ ↑W'.ends ∩ K, ∃ z ∈ ↑W'.ends ∩ K, W'.height y < W'.height z ∧
      W'.sign y = -1 ∧ W'.sign z = -1 ∧ W'.state y < W'.state z ∧
      stateValue (W'.state y) + stateValue (W'.state z) = stateValue (W.state x) ∧
      ∀ b, x ∈ range (S.edge b) → ∀ w ∈ ↑W.ends ∩ range (S.edge b), w ∉ K →
        (W.height w < W.height x ↔ W'.height w < W'.height y) ∧
          (W.height w < W.height x ↔ W'.height w < W'.height z)

/-- In the half-disc `W` shows two strands that leave the surface at the neighbouring ends `x₁` and
`x₂`, the lower end having the larger state.  In `W₁` the two states are exchanged.  In `W₂` they
are exchanged and the strands are replaced by two edges into a vertex, joined by an edge to a vertex
with two edges to the ends. -/
def IsHeightExchange (φ : ℂ → F) (W W₁ W₂ : S.StatedA2Web) : Prop :=
  let K := φ '' halfDisc
  W.AgreeOffHalfDisc φ W₂ ∧ W.HalfDiscCounts φ 0 0 2 2 ∧
    LocalMove.RimReached W.web.1 K (φ '' halfRim) ∧ W.HeightsAlong φ ∧
    W₂.HalfDiscCounts φ 2 0 2 2 ∧ IsConnected (W₂.web.1.support ∩ K) ∧ W₂.HeightsAlong φ ∧
    ∃ x₁ ∈ ↑W.ends ∩ K, ∃ x₂ ∈ ↑W.ends ∩ K, W.height x₁ < W.height x₂ ∧
      ¬ W.HalfDiscJoined φ x₁ x₂ ∧ W.sign x₁ = -1 ∧ W.sign x₂ = -1 ∧ W.state x₂ < W.state x₁ ∧
      W₁.ends = W.ends ∧ W₁.sign = W.sign ∧ W₁.web.1 = W.web.1 ∧ W₁.height = W.height ∧
      W₁.state x₁ = W.state x₂ ∧ W₁.state x₂ = W.state x₁ ∧
      (∀ y ∈ W.ends, y ≠ x₁ → y ≠ x₂ → W₁.state y = W.state y) ∧
      ∃ y₁ ∈ ↑W₂.ends ∩ K, ∃ y₂ ∈ ↑W₂.ends ∩ K, W₂.height y₁ < W₂.height y₂ ∧
        W₂.sign y₁ = -1 ∧ W₂.sign y₂ = -1 ∧ W₂.state y₁ = W.state x₂ ∧ W₂.state y₂ = W.state x₁ ∧
        ∀ b, x₁ ∈ range (S.edge b) → ∀ w ∈ ↑W.ends ∩ range (S.edge b), w ∉ K →
          (W.height w < W.height x₁ ↔ W₂.height w < W₂.height y₁) ∧
            (W.height w < W.height x₂ ↔ W₂.height w < W₂.height y₂) ∧
            ¬ (W.height x₁ < W.height w ∧ W.height w < W.height x₂)

/-- In the half-disc `W` shows a vertex with two edges that leave the surface at neighbouring ends
with equal states. -/
def IsEqualStateFork (φ : ℂ → F) (W : S.StatedA2Web) : Prop :=
  let K := φ '' halfDisc
  W.IsHalfDiscLocal φ ∧ W.HalfDiscCounts φ 1 0 1 2 ∧ IsConnected (W.web.1.support ∩ K) ∧
    ∃ y ∈ ↑W.ends ∩ K, ∃ z ∈ ↑W.ends ∩ K, y ≠ z ∧ W.sign y = -1 ∧ W.sign z = -1 ∧
      W.state y = W.state z ∧
      ∀ b, y ∈ range (S.edge b) → ∀ w ∈ ↑W.ends ∩ range (S.edge b), w ∉ K →
        (W.height w < W.height y ↔ W.height w < W.height z)

/-- In the half-disc `W` shows a vertex with three edges that leave the surface at neighbouring
ends, whose states have the values `-1`, `0`, `1` in increasing order of the heights.  In `W'` the
half-disc is empty. -/
def IsBoundaryTripod (φ : ℂ → F) (W W' : S.StatedA2Web) : Prop :=
  let K := φ '' halfDisc
  W.AgreeOffHalfDisc φ W' ∧ W.HalfDiscCounts φ 1 0 0 3 ∧ IsConnected (W.web.1.support ∩ K) ∧
    W.HeightsAlong φ ∧ W'.web.1.support ∩ K = ∅ ∧
    ∃ x ∈ ↑W.ends ∩ K, ∃ y ∈ ↑W.ends ∩ K, ∃ z ∈ ↑W.ends ∩ K,
      W.height x < W.height y ∧ W.height y < W.height z ∧
      W.sign x = -1 ∧ W.sign y = -1 ∧ W.sign z = -1 ∧
      stateValue (W.state x) = -1 ∧ stateValue (W.state y) = 0 ∧ stateValue (W.state z) = 1 ∧
      ∀ b, x ∈ range (S.edge b) → ∀ w ∈ ↑W.ends ∩ range (S.edge b), w ∉ K →
        W.height w < W.height x ∨ W.height z < W.height w

end StatedA2Web

end ArcMarkedSurface

namespace Kuperberg

open ArcMarkedSurface LabeledManifoldGraph.WithCrossings

/-- The parameter of `Kuperberg.a2Relations` which belongs to Higgins' parameter `t = q^(1/3)`.  It
is the inverse of `t`: a positive crossing is `t²` times the web without it plus `t⁻¹` times the web
with two vertices. -/
def interiorParameter {R : Type*} [CommRing R] (t : Rˣ) : Rˣ := t⁻¹

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Fact (Module.finrank ℝ E = 2)] [TopologicalSpace H] {𝓝 : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] (S : ArcMarkedSurface 𝓝 F)
  (o : ManifoldOrientation 𝓝 F) (R : Type*) [CommRing R] (t : Rˣ)
  {A : Type v} [Ring A] [Algebra R A]

/-- The map `g` from the stated webs to the algebra `A` is a skein map: isotopic webs have one
value; the relations of A2-webs hold in discs inside the surface, a positive crossing being `t²`
times the web without it plus `t⁻¹` times the web with two vertices; two ends may change places,
with a crossing.  At the boundary edges: a strand that enters at an end whose state has the value
`i` is `(-1) ^ i * t ^ (8 - 3 * i)` times the fork with two leaving ends; two leaving ends in the
wrong order are `t⁻³` times those with the states exchanged, plus the web with two vertices; a fork
with equal states is `0`; and a tripod with the three states in order may be left out, which gives
the factor `t⁻¹⁵`.  The empty web is `1`, and stacking is the product, the upper web being the left
factor. -/
def IsSLThreeStatedSkeinMap (g : S.StatedA2Web → A) : Prop :=
  (∀ W W', W.Isotopic W' → g W = g W') ∧
    ((∀ (B : Finset F)
      (hB : ∀ x ∈ B, ∃ b, ∃ s : unitInterval, 0 < (s : ℝ) ∧ (s : ℝ) < 1 ∧ S.edge b s = x)
      (ε : F → SignType) (σ : F → Fin 3) (h : F → ℝ) (hh : ∀ b, InjOn h (↑B ∩ range (S.edge b))),
      ∀ x ∈ a2Relations 𝓝 R (interiorParameter t) o (B : Set F) ε,
        x.sum (fun D c => c • g ⟨B, hB, ε, D, σ, h, hh⟩) = 0) ∧
    (∀ b φ (W W' : S.StatedA2Web), S.IsPositiveHalfDisc o b φ → W.IsEndExchange φ W' →
      g W = g W') ∧
    (∀ b φ (W W' : S.StatedA2Web) x, S.IsPositiveHalfDisc o b φ → W.IsBadEndSplitting φ W' x →
      g W = (↑((-1) ^ stateValue (W.state x) * t ^ (8 - 3 * stateValue (W.state x))) : R) •
        g W') ∧
    (∀ b φ (W W₁ W₂ : S.StatedA2Web), S.IsPositiveHalfDisc o b φ →
      W.IsHeightExchange φ W₁ W₂ → g W = (↑(t ^ (-3 : ℤ)) : R) • g W₁ + g W₂) ∧
    (∀ b φ (W : S.StatedA2Web), S.IsPositiveHalfDisc o b φ → W.IsEqualStateFork φ → g W = 0) ∧
    ∀ b φ (W W' : S.StatedA2Web), S.IsPositiveHalfDisc o b φ → W.IsBoundaryTripod φ W' →
      g W = (↑(t ^ (-15 : ℤ)) : R) • g W') ∧
    (∀ W : S.StatedA2Web, W.web.1.support = ∅ → g W = 1) ∧
    ∀ W W₁ W₂ : S.StatedA2Web, W.IsStacking W₁ W₂ → g W₁ * g W₂ = g W

/-- The algebra `A` is the SL₃ stated skein algebra of the marked surface `S`: the values of its
skein map generate it, and every skein map comes from an algebra map on it. -/
structure SLThreeStatedSkeinAlgebra (A : Type v) [Ring A] [Algebra R A] where
  /-- The class of a stated web. -/
  of : S.StatedA2Web → A
  isSkeinMap : IsSLThreeStatedSkeinMap S o R t of
  adjoin_eq_top : Algebra.adjoin R (range of) = ⊤
  exists_lift : ∀ (B : Type v) [Ring B] [Algebra R B] (g : S.StatedA2Web → B),
    IsSLThreeStatedSkeinMap S o R t g → ∃ φ : A →ₐ[R] B, ∀ W, φ (of W) = g W

end Kuperberg
