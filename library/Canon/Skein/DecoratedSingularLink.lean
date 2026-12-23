/-
Decorated singular framed links and the combinations of framed links that they stand for.
-/
import Canon.Skein.Kauffman

/-!
# Decorated singular framed links

A singular framed link in a 3-manifold `M` is a union of bands which is a framed link except
that at finitely many double points two pieces of bands cross each other in a common plane.  A
double point is resolved in two ways, by pushing one or the other of the two pieces off the
plane, and a dot at the double point says which of the two resolutions is counted positively.
A singular link with a dot at every double point is a decorated link; it stands for the signed
sum of the `2 ^ n` framed links that resolve its `n` double points, an element of the complex
vector space on the isotopy classes of framed links of `M`.

## Main definitions

* `Skein.DecoratedSingularLink I M n`: the decorated singular framed links of `M` with `n`
  double points.
* `Skein.DecoratedSingularLink.resolutionSum K`: the signed sum of the resolutions of `K`.

## Auxiliary definitions

* `Skein.doublePointTangle`: the standard picture of a double point in `ℝ³`.
* `Skein.IsCoordinateBall I φ`: `φ` parametrises a coordinate ball of `M`.
* `Skein.resolutionSet S φ ε`: the set `S` with the crossings chosen by `ε` put in the balls.
* `Skein.DecoratedSingularLink.resolution K ε`: a resolution of `K`, as a framed link.
* `Skein.FramedLink.isotopyClass L`: the isotopy class of the framed link `L`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

/-- The standard double point in `ℝ³`, with coordinates `(x, y, z) = (p 0, p 1, p 2)`: the two
bands of half-width `1/4` along the `x`-axis and along the `y`-axis in the plane `z = 0`.  They
meet in a square about the origin, the double point.  It is the standard crossing and the
crossing with the other strand on top with both strands pressed into the plane. -/
def doublePointTangle : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | |p 1| ≤ 1 / 4 ∧ p 2 = 0} ∪ {p | |p 0| ≤ 1 / 4 ∧ p 2 = 0}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The map `φ : ℝ³ → M` parametrises a coordinate ball of the manifold `M`: it is smooth, at
every point its differential is a linear isomorphism, and it is injective on the standard ball.
The image of the standard ball is then a smoothly embedded closed cube.  No orientation of `M`
is used. -/
def IsCoordinateBall (φ : EuclideanSpace ℝ (Fin 3) → M) : Prop :=
  ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ φ ∧
    (∀ p, Function.Bijective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I φ p)) ∧
    Set.InjOn φ standardBall

/-- The subset of `M` obtained from the set `S` by emptying the balls `φ j` and putting into the
`j`-th ball the image of the standard crossing if `ε j` is true and of the crossing with the
other strand on top if `ε j` is false. -/
def resolutionSet {n : ℕ} (S : Set M) (φ : Fin n → EuclideanSpace ℝ (Fin 3) → M)
    (ε : Fin n → Bool) : Set M :=
  (S \ ⋃ j, φ j '' standardBall) ∪
    ⋃ j, φ j '' ((if ε j then crossingTangle else oppositeCrossingTangle) ∩ standardBall)

variable (M) in
/-- A decorated singular framed link with `n` double points in the manifold `M`.

The singular link is the subset `carrier` of `M`.  About the `j`-th double point there is a
coordinate ball `ball j`; these balls are pairwise disjoint, and in each of them the singular
link is the standard double point: two flat bands crossing in a plane.  The two resolutions of
the `j`-th double point replace it, inside the ball, by the standard crossing, where the band
along the first axis passes over the other one, or by the crossing with the other strand on
top.  Every one of the `2 ^ n` sets obtained by resolving all double points is a framed link:
it is swept out by a family of pairwise disjoint embedded annuli, of which the two bands of
each crossing are pieces run through lengthwise.

The decoration is `dot`: if `dot j` is true, the dot at the `j`-th double point marks the
resolution by the standard crossing of `ball j` as the positive one, and if it is false, the
resolution by the crossing with the other strand on top.

See more: bullock-frohman-kania-bartoszynska-understanding p.10
See more: bullock-frohman-kania-bartoszynska-understanding p.10
Convention: a double point comes with a coordinate cube in which the link is two flat bands crossing in a plane; `dot j` true means that the resolution with the band along the first axis on top is the one counted positively. No orientation of `M` is used.
-/
@[ext]
structure DecoratedSingularLink (n : ℕ) where
  /-- The union of the bands of the singular link. -/
  carrier : Set M
  /-- The coordinate balls about the double points. -/
  ball : Fin n → EuclideanSpace ℝ (Fin 3) → M
  /-- The decoration: which resolution of each double point is the positive one. -/
  dot : Fin n → Bool
  /-- Each ball is a coordinate ball. -/
  isCoordinateBall : ∀ j, IsCoordinateBall I (ball j)
  /-- The balls are pairwise disjoint. -/
  pairwise_disjoint :
    Pairwise fun i j => Disjoint (ball i '' standardBall) (ball j '' standardBall)
  /-- In each ball the singular link is the standard double point. -/
  inter_ball : ∀ j,
    carrier ∩ ball j '' standardBall = ball j '' (doublePointTangle ∩ standardBall)
  /-- Every resolution is swept out by a family of bands, of which the two bands of each
  crossing are lengthwise pieces. -/
  exists_bands : ∀ ε : Fin n → Bool, ∃ (m : ℕ) (b : Fin m → ℝ × ℝ → M), IsBandFamily I b ∧
    resolutionSet carrier ball ε = bandSet b ∧
    ∀ j, IsCrossStrip b (ball j) (if ε j then overStrip else oppositeOverStrip) ∧
      IsCrossStrip b (ball j) (if ε j then underStrip else oppositeUnderStrip)

variable {I} in
/-- The isotopy class of a framed link of `M`. -/
def FramedLink.isotopyClass (L : FramedLink I M) : LinkClass I M :=
  Quotient.mk (FramedLink.isotopySetoid I M) L

namespace DecoratedSingularLink

variable {I} {n : ℕ}

/-- The resolution of the decorated singular link `K` chosen by `ε`: the framed link obtained
by replacing the `j`-th double point by the standard crossing of its ball if `ε j` is true, and
by the crossing with the other strand on top if `ε j` is false. -/
def resolution [T2Space M] [IsManifold I ∞ M] (K : DecoratedSingularLink I M n) (ε : Fin n → Bool) :
    FramedLink
    I M where
  carrier := resolutionSet K.carrier K.ball ε
  exists_bands := by
    obtain ⟨m, b, hb, hS, -⟩ := K.exists_bands ε
    exact ⟨m, b, hb, hS⟩

/-- The element of the complex vector space on the isotopy classes of framed links of `M` that
the decorated singular link `K` with `n` double points stands for: the sum over its `2 ^ n`
resolutions of the class of the resolution, taken with the sign `+` or `-` according as the
number of double points resolved against their dots is even or odd.

So a decorated link without double points stands for its own class, and a decorated link with
a double point stands for the difference of the two decorated links in which that double point
is resolved, the one resolved as the dot says being counted positively.

See more: bullock-frohman-kania-bartoszynska-understanding p.10
See more: bullock-frohman-kania-bartoszynska-understanding p.10
Convention: framed links are taken up to isotopy, as in the source, so the element lies in the free complex vector space on the isotopy classes (`Skein.LinkClass`); the recursion of the source is unrolled into one sum over all resolutions.
-/
def resolutionSum [T2Space M] [IsManifold I ∞ M] (K : DecoratedSingularLink I M n) : LinkClass I M
    →₀ ℂ :=
  ∑ ε : Fin n → Bool, (∏ j, if ε j = K.dot j then (1 : ℂ) else -1) •
    Finsupp.single (K.resolution ε).isotopyClass 1

end DecoratedSingularLink

end Skein
