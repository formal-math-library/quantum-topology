/-
Holomorphic rectangles that are cut out transversally.
-/
import Canon.FloerApplications.ContactIndependence.TriangleOperator
import Canon.Published5.HolomorphicRectangle

/-!
# Regular holomorphic rectangles

For a family `J` of almost complex structures over the rectangles of all heights the holomorphic
rectangles of a class are the pairs `(h, u)` of a height and a map that solve
`∂u/∂s + J_h ∂u/∂t = 0` on the strip with the two points `(0, 0)` and `(0, h)` marked on its edge.
Such a pair is regular when these spaces are cut out transversally there: the linearised equation,
in which the height varies too, is onto.

To vary the height, a rectangle of height `h + τ` is read on the one of height `h` through the map
`(s, t) ↦ (s, t + τ χ(t))` of the strip, which moves the fourth vertex and keeps the three others.

## Main definitions

* `Published5.rectangleOperator`: the operator of a frame along a rectangle.
* `Published5.IsRectangleFrame`: a frame along a rectangle, with the linearised equation.
* `Published5.heightDerivative`: the derivative of the equation in the height.
* `Published5.IsRegularRectangle J φ h u`: the holomorphic rectangle `u` of height `h` is regular.
-/

open scoped Manifold ContDiff Topology
open Set HeegaardFloer FloerAnalysis FarFloer.ContactIndependence

noncomputable section

namespace Published5

variable {d : ℕ}

/-- The rectangle of height `h` in the coordinates of the strip: the strip without the two vertices
`(0, 0)` and `(0, h)` on its edge. -/
def rectangleStrip (h : ℝ) : Set (ℝ × ℝ) :=
  strip \ {(0, 0), (0, h)}

/-- The point of the strip with the coordinates `q` of the end at the vertex `(0, h)`: they are
those of the third end of the triangle, moved up by `h`. -/
def vertexPoint (h : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  cornerPoint q + (0, h)

/-- The admitted right-hand sides: smooth on the rectangle, zero off it, and decaying exponentially
with all derivatives at the four ends, at the two vertices on the edge in their own coordinates. -/
def rectangleTargets (d : ℕ) (h : ℝ) : Set (ℝ × ℝ → Fin d → ℂ) :=
  {f | (∀ p ∉ rectangleStrip h, f p = 0) ∧ ContDiffOn ℝ ∞ f (rectangleStrip h) ∧
    ConvergesAtEnd f (fun _ => 0) (-1) ∧ ConvergesAtEnd f (fun _ => 0) 1 ∧
    ConvergesAtEnd (f ∘ vertexPoint 0) (fun _ => 0) (-1) ∧
    ConvergesAtEnd (f ∘ vertexPoint h) (fun _ => 0) (-1)}

/-- The admitted unknowns: those that are, in addition, real on the edges. -/
def rectangleSections (d : ℕ) (h : ℝ) : Set (ℝ × ℝ → Fin d → ℂ) :=
  {ξ | ξ ∈ rectangleTargets d h ∧ ∀ t : ℝ, ξ (0, t) ∈ realVectors d ∧ ξ (1, t) ∈ realVectors d}

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The representative `r` read in the coordinates of the end at the vertex `(0, h)`, where its
operator is `∂/∂σ + A ∂/∂τ + B'`: the map and frame are composed with `vertexPoint h` and, for the
derivative `a + i b` of that map, `B' = (a - b A) B`. -/
def vertexRep (r : StripRep d X) (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (h : ℝ) :
    StripRep d X :=
  (r.map ∘ vertexPoint h, r.frame ∘ vertexPoint h, r.coframe ∘ vertexPoint h, fun q =>
    (scaleBy (starRingEnd ℂ (cornerDerivative q)) (frameStructure r K (vertexPoint h q))).comp
      (r.potential (vertexPoint h q)))

/-- The operator `ρ (∂ξ/∂s + A ∂ξ/∂t + B ξ)` of the representative `r` on the rectangle of height
`h`: that of the triangle, times the weight at the fourth vertex. -/
def rectangleOperator (r : StripRep d X) (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (h : ℝ)
    (ξ : ℝ × ℝ → Fin d → ℂ) (p : ℝ × ℝ) : Fin d → ℂ :=
  triangleWeight (p - (0, h)) • triangleOperator r K ξ p

/-- The operator of `r` is, inside the rectangle of height `h`, the derivative at the map `u` of
the equation `∂u/∂s + K ∂u/∂t = 0` times the weights, written in the chart at each point: it
carries `ξ` to `D_u ξ = ∂ξ/∂s + K ∂ξ/∂t + (D_ξ K) ∂u/∂t`. -/
def IsRectangleLinearization (r : StripRep d X) (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)
    (h : ℝ) : Prop :=
  ∀ ξ ∈ rectangleSections d h, ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
    r.frame p (rectangleOperator r K h ξ p) = (triangleWeight (p - (0, h)) * triangleWeight p) •
      (fderiv ℝ (fun p' => r.frameInChart (r.map p) p' (ξ p')) p (1, 0) +
        (show Fin d → ℂ from K (stripPoint p) (r.map p)
          (fderiv ℝ (fun p' => r.frameInChart (r.map p) p' (ξ p')) p (0, 1))) +
        fderiv ℝ (fun e => familyInChart 𝓘(ℝ, Fin d → ℂ) K (r.map p) (stripPoint p, e))
            (extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map p) (r.map p)) (r.frame p (ξ p))
          (fderiv ℝ (fun p' => extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map p) (r.map p')) p (0, 1)))

/-- The representative `r` is a *frame along the rectangle* `u` of height `h`, which connects `x`,
`y`, `v`, `w` for the subsets `Tα`, `Tβ`, `Tγ`, `Tδ`: its map is `u`, its frame is smooth and
invertible and carries `ℝ^d` to the tangent spaces of `Tα` at `s = 1` and, at `s = 0`, of `Tβ` for
`t < 0`, of `Tγ` for `0 < t < h` and of `Tδ` for `h < t`, its potential is smooth, it has its ends
at `x`, `y`, `v`, `w`, and its operator is the equation of the family `K` linearised at `u`. -/
def IsRectangleFrame [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] (r : StripRep d X)
    (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (h : ℝ) (Tα Tβ Tγ Tδ : Set X) (x y v w : X)
    (u : C(Metric.closedBall (0 : ℂ) 1, X)) : Prop :=
  (∀ p ∈ rectangleStrip h, r.map p = diskExtension u (stripPoint p)) ∧
    (∀ p ∈ rectangleStrip h, (r.frame p).comp (r.coframe p) = ContinuousLinearMap.id ℝ _ ∧
      (r.coframe p).comp (r.frame p) = ContinuousLinearMap.id ℝ _) ∧
    ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun a => (⟨r.map a.1, r.frame a.1 a.2⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X))
      (rectangleStrip h ×ˢ univ) ∧
    ContDiffOn ℝ ∞ r.potential (rectangleStrip h) ∧
    (∀ t : ℝ, r.frame (1, t) '' realVectors d = tangentVectors Tα (r.map (1, t)) ∧
      (t < 0 → r.frame (0, t) '' realVectors d = tangentVectors Tβ (r.map (0, t))) ∧
      (0 < t → t < h → r.frame (0, t) '' realVectors d = tangentVectors Tγ (r.map (0, t))) ∧
      (h < t → r.frame (0, t) '' realVectors d = tangentVectors Tδ (r.map (0, t)))) ∧
    (r.HasEnd x (-1) ∧ (vertexRep r K 0).HasEnd y (-1) ∧ (vertexRep r K h).HasEnd v (-1) ∧
      r.HasEnd w 1) ∧
    IsRectangleLinearization r K h

/-- The smooth function `χ` of the time has compact support, is zero near `0` and one near `h`. -/
def IsVertexCutoff (h : ℝ) (χ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ χ =ᶠ[𝓝 0] 0 ∧ χ =ᶠ[𝓝 h] 1

/-- The derivative of the equation in the height, at the map of `r`.  The map
`(s, t) ↦ (s, t + τ χ(t))` carries the rectangle of height `h` to that of height `h + τ`; read
through it the equation there is `∂u/∂s + J' ∂u/∂t = 0` with `J' = J_{h + τ} / (1 + τ χ'(t))`, and
its derivative is `(∂J'/∂τ) ∂u/∂t`. -/
def heightDerivative (r : StripRep d X) (J : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (h : ℝ)
    (χ : ℝ → ℝ) (p : ℝ × ℝ) : Fin d → ℂ :=
  open Classical in
  if p ∈ rectangleStrip h then
    (triangleWeight (p - (0, h)) * triangleWeight p) • r.coframe p
      (deriv (F := (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
          (fun τ => (1 + τ * deriv χ p.2)⁻¹ •
            J (h + τ) (stripPoint (p.1, p.2 + τ * χ p.2)) (r.map p)) 0
        (fderivWithin ℝ (fun p' => extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map p) (r.map p')) strip p
          (0, 1)))
  else 0

/-- The holomorphic rectangle `u` of height `h` in the class `φ` is *regular* for the family `J` of
almost complex structures over the rectangles: the moduli space is cut out transversally at
`(h, u)`.  The equation `∂u/∂s + J_h ∂u/∂t = 0` linearised at this pair, in the map and in the
height, is onto: it sends `(c, ξ)` to `D_u ξ + c ∂/∂h`, where
`D_u ξ = ∂ξ/∂s + J_h ∂ξ/∂t + (D_ξ J_h) ∂u/∂t`.

See more: ozsvath-szabo-holomorphic-disks p.75 ; ozsvath-szabo-holomorphic-disks p.73 ; ozsvath-szabo-holomorphic-disks p.21
Convention: sections that decay exponentially with all derivatives at the four vertices replace the weighted Sobolev spaces; the frame along `u` and the cut-off that moves the fourth vertex do not matter; any manifold and any four subsets; `J` is meant to be a smooth family of almost complex structures. -/
def IsRegularRectangle [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
    (J : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) {Tα Tβ Tγ Tδ : Set X} {x y v w : X}
    (φ : RectangleClass Tα Tβ Tγ Tδ x y v w) (h : ℝ) (u : C(Metric.closedBall (0 : ℂ) 1, X)) :
    Prop :=
  (h, u) ∈ rectangleModuli 𝓘(ℝ, Fin d → ℂ) J φ ∧ ∃ (r : StripRep d X) (χ : ℝ → ℝ),
    IsRectangleFrame r (J h) h Tα Tβ Tγ Tδ x y v w u ∧ IsVertexCutoff h χ ∧
    ∀ f ∈ rectangleTargets d h, ∃ c : ℝ, ∃ ξ ∈ rectangleSections d h,
      rectangleOperator r (J h) h ξ + c • heightDerivative r J h χ = f

end Published5

end
