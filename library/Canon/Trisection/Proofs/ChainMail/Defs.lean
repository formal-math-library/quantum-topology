/-
The objects that carry the chain mail of a triangulation into the level of a node.
-/
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.Picture.LevelPicture
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.Regions
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DehnFilling
import Canon.Bridge.Proofs.Manifold.ClosedOriented
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.PairValue

/-!
# The chain mail of a triangulation in the level of a node

In barycentric coordinates listed as `a₁ ≥ a₂ ≥ ⋯` the height is `h = a₁ + a₂ - 2 a₃`, and
`h / 3 + (a₃ - a₄)` is the mean of the three greatest less the fourth.  The hypersurface on which
the greater of `h - l` and that mean less `c` vanishes is the part of the level set `h = 1 / 2`
beside no triangle, rescaled, with a solid torus for each triangle whose core goes round the
triangle.  A level model is such a closed manifold: the part of the level set, and tori attached
along its rims with the meridional angle of the triangle as angle of the disc.

A manifold with loops is a sphere join of another when it is the other, less discs off the loops,
glued to the three-sphere less as many discs.

## Main definitions

* `HandleCalculus.ChainMail.topMean`, `defect`, `climb`: the functions of the coordinates;
* `HandleCalculus.ChainMail.levelBody`, `levelRim`: the parts of the level set;
* `HandleCalculus.ChainMail.IsLevelModel`: the level as the body with the tori;
* `HandleCalculus.ChainMail.torusBand`: the framed core of a torus;
* `HandleCalculus.ChainMail.IsSphereJoin`: joining to a sphere along pairs of discs.
-/

open Set Metric Function Topology
open scoped Manifold ContDiff
open Canon (ClosedOrientedManifold SphereThree OrientedCombinatorialFourManifold differential)
open Canon.CraneYetter (ranked height drop levelSet level corner levelPart triangleTorus meridian
  fingerSide arcEnd arcSimplex isPositive)

noncomputable section

namespace HandleCalculus.ChainMail

/-- The model of three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

section Functions

variable {ι : Type*} [Fintype ι]

/-- The mean of the three greatest coordinates less the fourth. -/
def topMean (x : ι → ℝ) : ℝ := height x / 3 + drop x

/-- Negative where the height is below `l` and the mean of the three greatest coordinates exceeds
the fourth by less than `c`: round the barycentres of the simplices of dimension three and four
and the segments joining them. -/
def defect (l c : ℝ) (x : ι → ℝ) : ℝ := max (height x - l) (topMean x - c)

/-- The function of the coordinates that the field increases: the sum of the squares and a
multiple of the greatest coordinate. -/
def climb (ε : ℝ) (x : ι → ℝ) : ℝ := ∑ i, x i ^ 2 + ε * ranked 0 x

end Functions

section Model

variable {V : Type} [DecidableEq V] [Fintype V] (W : OrientedCombinatorialFourManifold V)

/-- The part of the level set beside no triangle. -/
def levelBody : Set (levelSet W.toAbstractSimplicialComplex level) := {y | drop y.1 ≤ corner}

/-- The boundary of that part at a triangle. -/
def levelRim (Δ : W.Simplex 2) : Set (levelSet W.toAbstractSimplicialComplex level) :=
  levelBody W ∩ Subtype.val ⁻¹' triangleTorus W.toAbstractSimplicialComplex level corner Δ.vertices

/-- The closed manifold `Y` is, by `β` and `torus`, the body of the level set with a solid torus
attached along each rim, the angle in the disc of a torus being the meridional one of the
triangle; the tori are smooth and positive near their cores, and their circles run along the arcs
of the blocks, from the face where an arc enters to the one where it leaves. -/
structure IsLevelModel (Y : ClosedOrientedManifold 3)
    (β : levelSet W.toAbstractSimplicialComplex level → Y.carrier)
    (torus : W.Simplex 2 → Circle × ℂ → Y.carrier) : Prop where
  continuousOn_body : ContinuousOn β (levelBody W)
  injOn_body : InjOn β (levelBody W)
  continuousOn_torus : ∀ Δ, ContinuousOn (torus Δ) {p | ‖p.2‖ ≤ 1}
  torus_inj : ∀ Δ Δ', ∀ p ∈ {p : Circle × ℂ | ‖p.2‖ ≤ 1}, ∀ p' ∈ {p : Circle × ℂ | ‖p.2‖ ≤ 1},
    torus Δ p = torus Δ' p' → Δ = Δ' ∧ p = p'
  /-- The body and the open tori fill the manifold. -/
  cover : ∀ z, z ∈ β '' levelBody W ∨ ∃ Δ p, ‖(p : Circle × ℂ).2‖ < 1 ∧ torus Δ p = z
  /-- The body does not meet the open tori. -/
  body_ne : ∀ y ∈ levelBody W, ∀ Δ p, ‖(p : Circle × ℂ).2‖ < 1 → β y ≠ torus Δ p
  /-- The boundary of a torus is the rim at its triangle. -/
  rim_iff : ∀ Δ, ∀ y ∈ levelBody W,
    y ∈ levelRim W Δ ↔ ∃ p, ‖(p : Circle × ℂ).2‖ = 1 ∧ β y = torus Δ p
  /-- There the angle of the disc is the meridional one. -/
  angle : ∀ Δ, ∀ y ∈ levelBody W, ∀ p, ‖(p : Circle × ℂ).2‖ = 1 → β y = torus Δ p →
    p.2 = (meridian Δ.1 y.1 : ℂ)
  /-- Near their cores the tori are smooth and positive. -/
  core : ∀ Δ, ∃ r : ℝ, 0 < r ∧ ∀ q : ℝ × ℂ, ‖q.2‖ < r →
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (torus Δ ∘ Canon.Link.tubeCover) q ∧
      Canon.IsPositiveFrame (Y.orientation.orient (torus Δ (Canon.Link.tubeCover q))) fun i =>
        differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (torus Δ ∘ Canon.Link.tubeCover) q
          (![(1, 0), (0, 1), (0, Complex.I)] (Fin.cast finrank_euclideanSpace_fin i))
  /-- For each triangle some 4-simplex holds a whole meridian of its torus, and a turn of the
  circle across that simplex runs from the face where the arc enters to that where it leaves. -/
  sector : ∀ Δ, ∃ (ξ : W.Simplex 4) (a : Fin 10) (t : ℝ), arcSimplex ξ a = Δ ∧
    (∀ y ∈ levelBody W, ∀ w : ℂ, ‖w‖ = 1 → β y = torus Δ (Circle.exp t, w) →
      y ∈ levelPart W ξ.vertices) ∧
    ∃ (w : ℂ) (t₀ t₁ : ℝ), ‖w‖ = 1 ∧ t₀ < t ∧ t < t₁ ∧ t₁ < t₀ + 2 * Real.pi ∧
      (∀ y ∈ levelBody W, ∀ s ∈ Icc t₀ t₁, β y = torus Δ (Circle.exp s, w) →
        y ∈ levelPart W ξ.vertices) ∧
      (∀ y ∈ levelBody W, β y = torus Δ (Circle.exp t₀, w) →
        y ∈ levelPart W (fingerSide W ξ (arcEnd (isPositive W ξ) a false).1).1.vertices) ∧
      ∀ y ∈ levelBody W, β y = torus Δ (Circle.exp t₁, w) →
        y ∈ levelPart W (fingerSide W ξ (arcEnd (isPositive W ξ) a true).1).1.vertices

/-- The core of a torus, of period one, framed by the real direction of the disc. -/
def torusBand {Y : ClosedOrientedManifold 3} (torus : W.Simplex 2 → Circle × ℂ → Y.carrier)
    (Δ : W.Simplex 2) (t : ℝ) : TangentBundle (𝓡 3) Y.carrier :=
  ⟨torus Δ (Canon.Link.tubeCover (t, 0)),
    mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (torus Δ ∘ Canon.Link.tubeCover) (t, 0) ((0 : ℝ), (1 : ℂ))⟩

end Model

/-- The manifold `N` with the loops `T'` is `Y` with the loops `T`, less discs off the loops,
glued along the boundary spheres to the three-sphere less as many discs, by maps of the two
pieces; the first is regular and positive at the loops, which it carries to `T'`. -/
def IsSphereJoin (ι : Type) (Y : ClosedOrientedManifold 3) {m : ℕ}
    (T : Fin m → ℝ → TangentBundle (𝓡 3) Y.carrier) (N : ClosedOrientedManifold 3)
    (T' : Fin m → ℝ → TangentBundle (𝓡 3) N.carrier) : Prop :=
  ∃ (disc : ι → E3 → Y.carrier) (star : ι → E3 → SphereThree) (fY : Y.carrier → N.carrier)
    (fO : SphereThree → N.carrier),
    (∀ i, IsOpenEmbedding (disc i) ∧ ∀ l t, (T l t).proj ∉ range (disc i)) ∧
    (∀ i, IsOpenEmbedding (star i)) ∧
    (Pairwise fun i j => Disjoint (disc i '' closedBall 0 1) (disc j '' closedBall 0 1)) ∧
    (Pairwise fun i j => Disjoint (star i '' closedBall 0 1) (star j '' closedBall 0 1)) ∧
    ContinuousOn fY (⋃ i, disc i '' ball 0 1)ᶜ ∧ ContinuousOn fO (⋃ i, star i '' ball 0 1)ᶜ ∧
    fY '' (⋃ i, disc i '' ball 0 1)ᶜ ∪ fO '' (⋃ i, star i '' ball 0 1)ᶜ = univ ∧
    InjOn fY (⋃ i, disc i '' ball 0 1)ᶜ ∧ InjOn fO (⋃ i, star i '' ball 0 1)ᶜ ∧
    (∀ y ∈ (⋃ i, disc i '' ball 0 1)ᶜ, ∀ q ∈ (⋃ i, star i '' ball 0 1)ᶜ,
      fY y = fO q ↔ ∃ i, ∃ v ∈ sphere (0 : E3) 1, y = disc i v ∧ q = star i v) ∧
    ∀ l t, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ fY (T l t).proj ∧
      (Manifold.Orientation.ofOther Y.orientation).PreservesAt
        (Manifold.Orientation.ofOther N.orientation) fY (T l t).proj ∧
      tangentMap (𝓡 3) (𝓡 3) fY (T l t) = T' l t

end HandleCalculus.ChainMail

end
