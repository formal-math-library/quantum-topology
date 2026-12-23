import Canon.Topology.Knot.Sphere.Equivalence
import Canon.Topology.ThreeManifold.KnotComplement

noncomputable section

open Set
open scoped Manifold

local notation "𝕊³" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

namespace SphereKnot

/-- A homeomorphism `h : S³ → S³` is orientation-preserving for the orientation `o` of `S³` if it
carries every positively oriented ball chart to a positively oriented one: whenever a chart
`β : [-1,1]³ → S³` is isotopic through tame balls to a chart of `SkeinCube.orientedCharts o`, so
is `h ∘ β`. Such a `β` is tame (the last stage of the isotopy is `β`), so no separate tameness
is asked. One direction only.
See more: Marc Kegel, The Legendrian knot complement problem, Remark 2.2, after Definition 2.1
(kegel-legendrian-knot-complement, pdf p. 3).
The notion is named, not defined, in print: this definition is the library's own.
Catalogue: none; auxiliary to qt-def-oriented-equivalence-of-knots-in-s3. -/
def SpherePreserves (o : ManifoldOrientation (𝓡 3) 𝕊³) (h : 𝕊³ ≃ₜ 𝕊³) : Prop :=
  ∀ β : C(SkeinCube, 𝕊³), (∃ β' ∈ SkeinCube.orientedCharts o, β ∈ isotopicBalls 𝕊³ β') →
    ∃ β' ∈ SkeinCube.orientedCharts o, (h : C(𝕊³, 𝕊³)).comp β ∈ isotopicBalls 𝕊³ β'

/-- Two knots `f, g : S¹ → S³` are orientedly (coarse) equivalent in `S³` oriented by `o` if an
orientation-preserving homeomorphism `h` of `S³` maps one to the other: `h '' range f = range g`.
This is coarse equivalence (`CoarseEquivalent`) where only orientation-preserving homeomorphisms
of `S³` are allowed. The orientation of `S³` is preserved; the knots' own directions are not
read (the print's links are subsets). Knots are bare maps; tameness is for the statements.
See more: Marc Kegel, The Legendrian knot complement problem, Remark 2.2, after Definition 2.1
(kegel-legendrian-knot-complement, pdf p. 3).
Catalogue: qt-def-oriented-equivalence-of-knots-in-s3. -/
def OrientedEquivalent (o : ManifoldOrientation (𝓡 3) 𝕊³) (f g : Circle → 𝕊³) : Prop :=
  ∃ h : 𝕊³ ≃ₜ 𝕊³, SpherePreserves o h ∧ h '' range f = range g

end SphereKnot
