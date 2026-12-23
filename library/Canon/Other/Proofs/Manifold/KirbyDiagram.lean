import Canon.Other.Proofs.Knot.Framed.FramingNumber
import Canon.Other.Proofs.Manifold.Morse.GradientLike
import Canon.Other.Proofs.Manifold.Oriented
import Canon.Other.Proofs.Manifold.Surgery.Presentation

/-!
# Kirby diagrams of closed four-manifolds

A framed link with some of its components dotted describes a handlebody with one 0-handle: pushed
spanning discs of the dotted unlink are removed from the 4-ball and 2-handles are attached along
the other components. A closed 4-manifold has this diagram when it is that handlebody with 3- and
4-handles attached, that is, when the complement of some wedge of circles in it is the interior
of the handlebody.

## Main definitions

* `Canon.SpatialFramedLink.IsHandlebodyEmbedding`: maps exhibiting the interior of the handlebody
  in a manifold.
* `Canon.SpatialFramedLink.IsKirbyDiagram`: Kirby diagrams of closed oriented 4-manifolds.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Module Metric

namespace Canon

namespace Link

variable (L : Link) (S : Finset (Fin L.numComponents))

/-- The discs `Δ i`, for `i` in `S`, are disjoint smoothly embedded closed discs whose boundary
circles are the components in `S`. They may meet the other components. -/
structure IsSpanningDiscs (Δ : Fin L.numComponents → ℂ → EuclideanSpace ℝ (Fin 3)) : Prop where
  smooth : ∀ i ∈ S, ContDiff ℝ ∞ (Δ i)
  immersive : ∀ i ∈ S, ∀ z ∈ closedBall (0 : ℂ) 1, Function.Injective (fderiv ℝ (Δ i) z)
  boundary : ∀ i ∈ S, Δ i '' sphere 0 1 = range (L.curve i)
  eq_imp : ∀ i ∈ S, ∀ j ∈ S, ∀ z ∈ closedBall (0 : ℂ) 1, ∀ w ∈ closedBall (0 : ℂ) 1,
    Δ i z = Δ j w → i = j ∧ z = w

/-- The spanning discs of the components in `S` pushed into the 4-ball: the radial annulus over
each of these components between the radii `1 / 2` and `1`, and the disc at radius `1 / 2`. -/
def pushedDiscs (Δ : Fin L.numComponents → ℂ → EuclideanSpace ℝ (Fin 3)) :
    Set (EuclideanSpace ℝ (Fin 4)) :=
  {x | (∃ i ∈ S, ∃ t, ∃ s ∈ Icc (1 / 2 : ℝ) 1, x = s • (toSphereThree (L.curve i t)).1) ∨
    ∃ i ∈ S, ∃ z ∈ closedBall (0 : ℂ) 1, x = (1 / 2 : ℝ) • (toSphereThree (Δ i z)).1}

/-- The open unit 4-ball less the pushed spanning discs of the dotted components. -/
def dottedBall (Δ : Fin L.numComponents → ℂ → EuclideanSpace ℝ (Fin 3)) :
    Set (EuclideanSpace ℝ (Fin 4)) :=
  ball 0 1 \ L.pushedDiscs S Δ

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W]
  [IsManifold (𝓡 4) ∞ W]

/-- The radius in the 4-ball of the point that a handle coordinate of modulus `r > 1` is glued to:
it runs from the boundary sphere at `r = 1` down to the radius `1 / √2`, above the pushed discs. -/
def collarRadius (r : ℝ) : ℝ := Real.sqrt ((1 + (r ^ 2)⁻¹) / 2)

end Link

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W]
  [IsManifold (𝓡 4) ∞ W]

namespace SpatialFramedLink

/-- The maps `ψ` and `σ i` exhibit in `W` the interior of the handlebody of the framed link
`F` with dotted components `S`: `τ` are tubes around the components with the framings of `F`, `ψ` is
an orientation-preserving open smooth embedding of the dotted ball,
and for each undotted component `σ i` is an open 2-handle `ℂ × ℂ`, the handles being embedded
disjointly; its part over `‖a‖ > 1` is the radial collar of the tube `τ i` in the ball and its
other part is new.


-/
structure IsHandlebodyEmbedding (F : SpatialFramedLink) (S : Finset (Fin F.numComponents))
    (o : ManifoldOrientation (𝓡 4) W)
    (τ : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
    (Δ : Fin F.numComponents → ℂ → EuclideanSpace ℝ (Fin 3))
    (ψ : EuclideanSpace ℝ (Fin 4) → W) (σ : {i // i ∉ S} → ℂ × ℂ → W) : Prop where
  tubes : F.toLink.HasTubeFramings τ F.framingNumber
  discs : F.toLink.IsSpanningDiscs S Δ
  ball_localDiffeomorph : ∀ x ∈ F.toLink.dottedBall S Δ, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ ψ x
  ball_injective : InjOn ψ (F.toLink.dottedBall S Δ)
  ball_oriented : ∀ x ∈ F.toLink.dottedBall S Δ, IsPositiveFrame (o.orient (ψ x))
    fun i => differential (𝓡 4) (𝓡 4) ψ x
      (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) 1)
  handle_localDiffeomorph : ∀ i p, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡 4) ∞ (σ i) p
  attach : ∀ (i : {i // i ∉ S}) (t : ℝ) (z : ℂ) (r : ℝ), 1 < r →
    σ i (r * unitPoint t, z) = ψ (Link.collarRadius r • (toSphereThree (τ i (t, z))).1)
  handle_injective : ∀ i j p q, σ i p = σ j q → i = j ∧ p = q
  core_notMem : ∀ i p, ‖p.1‖ ≤ 1 → σ i p ∉ ψ '' F.toLink.dottedBall S Δ

end SpatialFramedLink

/-- A wedge of circles in a 4-manifold: a base point and finitely many, possibly no, smoothly
immersed loops through it that are otherwise injective and disjoint and whose directions at the
base point are pairwise independent. -/
def IsCircleWedge (Γ : Set W) : Prop :=
  ∃ (k : ℕ) (p : W) (γ : Fin k → ℝ → W),
    (∀ i, ContMDiff 𝓘(ℝ) (𝓡 4) ∞ (γ i)) ∧ (∀ i, Function.Periodic (γ i) 1) ∧
    (∀ i, γ i 0 = p) ∧ (∀ i t, differential 𝓘(ℝ) (𝓡 4) (γ i) t 1 ≠ 0) ∧
    (∀ i j s t, γ i s = γ j t →
      (i = j ∧ ∃ n : ℤ, t = s + n) ∨ ((∃ n : ℤ, s = n) ∧ ∃ n : ℤ, t = n)) ∧
    (∀ i j, i ≠ j → LinearIndependent ℝ
      ![differential 𝓘(ℝ) (𝓡 4) (γ i) 0 1, differential 𝓘(ℝ) (𝓡 4) (γ j) 0 1]) ∧
    Γ = insert p (⋃ i, range (γ i))

/-- The function `f` orders the handles of a manifold about the handlebody exhibited by `ψ` and
`σ`: it is a Morse function, its sublevel at `b` lies in the handlebody and holds exactly the
critical points of index at most two, namely one minimum, as many points of index one as dotted
components and the centres of the 2-handles; it increases outwards along the radii over the
points off the link and falls along the cores of the 2-handles. Above `b` there are points of
index three and one maximum, so the sublevel is closed up by 3-handles and one 4-handle. -/
def SpatialFramedLink.IsClosingFunction (F : SpatialFramedLink)
    (S : Finset (Fin F.numComponents)) (Δ : Fin F.numComponents → ℂ → EuclideanSpace ℝ (Fin 3))
    (ψ : EuclideanSpace ℝ (Fin 4) → W) (σ : {i // i ∉ S} → ℂ × ℂ → W) (f : W → ℝ) (b : ℝ) :
    Prop :=
  IsMorseFunction (𝓡 4) f ∧
    {x | f x ≤ b} ⊆ ψ '' F.toLink.dottedBall S Δ ∪ ⋃ i, range (σ i) ∧
    (∀ x i, HasMorseIndex 4 f x i → (i ≤ 2 → f x < b) ∧ (3 ≤ i → b < f x)) ∧
    (∃! x, HasMorseIndex 4 f x 0) ∧ (∃! x, HasMorseIndex 4 f x 4) ∧
    {x | HasMorseIndex 4 f x 1}.ncard = S.card ∧
    (∀ x, HasMorseIndex 4 f x 2 ↔ ∃ i, σ i (0, 0) = x) ∧
    (∀ (i : {i // i ∉ S}) (u : ℂ), u ≠ 0 → ∀ r : ℝ, 0 < r →
      deriv (fun r : ℝ => f (σ i (r * u, 0))) r < 0) ∧
    ∀ q ∉ F.toLink.sphereImage, ∀ r ∈ Ioo (√2)⁻¹ 1, f (ψ (r • q.1)) ≤ b →
      0 < deriv (fun r : ℝ => f (ψ (r • q.1))) r

/-- The framed link `F` with the dotted components `S` is a Kirby diagram of the closed oriented
4-manifold: the dotted components are a zero-framed unlink, surgery on `F`, with every dot read
as the framing zero, gives the same oriented 3-manifold as surgery on some zero-framed unlink,
that is the sphere or a connected sum of copies of `S¹ × S²`, the complement of a wedge of
circles in the manifold is the interior of the handlebody got from the ball by hollowing out
2-handles along the dotted components and attaching 2-handles along the others with the framings
of `F`, and a Morse function orders these handles below the 3-handles and the 4-handle.


-/
def SpatialFramedLink.IsKirbyDiagram [T2Space W] [CompactSpace W] (F : SpatialFramedLink)
    (S : Finset (Fin F.numComponents))
    (o : ManifoldOrientation (𝓡 4) W) : Prop :=
  (∀ i ∈ S, F.framingNumber i = 0) ∧
    (∃ (U : SpatialFramedLink) (N : ClosedOrientedManifold 3),
      U.toLink = Link.unlink U.numComponents ∧ (∀ i, U.framingNumber i = 0) ∧
        F.IsSurgeryPresentation N.orientation ∧ U.IsSurgeryPresentation N.orientation) ∧
    ∃ τ Δ ψ σ Γ, F.IsHandlebodyEmbedding S o τ Δ ψ σ ∧ IsCircleWedge Γ ∧
      (ψ '' F.toLink.dottedBall S Δ) ∪ (⋃ i, range (σ i)) = Γᶜ ∧
      ∃ f b, F.IsClosingFunction S Δ ψ σ f b

end Canon

end
