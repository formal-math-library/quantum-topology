import Canon.Topology.Knot.Sphere.Equivalence
import Canon.Geometry.Hyperbolic.KnotComplement
import Canon.Skein.AmbientIsotopy

noncomputable section

open Function Set Topology

local notation "𝕊³" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
local notation "𝕍" => Circle × Metric.closedBall (0 : ℂ) 1

namespace SphereKnot

/-- A satellite pattern is a knot `k : S¹ → V` in the model solid torus
`V = S¹ × D²`. It is injective and lies in the interior `‖u‖ < 1` of `V`. It is not contained in
a ball in `V`: no open embedding `β : ℝ³ → V` has `range k ⊆ range β`. It is not isotopic to the
core `{u = 0}`: no ambient isotopy of `V` (with empty boundary, `Canon.Skein.AmbientIsotopic`)
carries `range k` onto the core. Both negative clauses are read in the model `V`, not in `S³`.
The `(2, 1)` curve `z ↦ (z², z/2)` is a pattern. The core `z ↦ (z, 0)` and a small circle in a
ball are not.
See more: purcell-hyperbolic-knot-theory, Definition 8.6, second paragraph (pdf p. 163).
See more: purcell-hyperbolic-knot-theory, Definition 8.6, second paragraph (continued) (pdf p. 164).
Catalogue: qt-def-satellite-pattern-and-companion-of-a-knot-in-s3. -/
def IsSatellitePattern (k : C(Circle, 𝕍)) : Prop :=
  Injective k ∧ (∀ z, ‖((k z).2 : ℂ)‖ < 1) ∧
    (¬∃ β : EuclideanSpace ℝ (Fin 3) → 𝕍, IsOpenEmbedding β ∧ range k ⊆ range β) ∧
    ¬Canon.Skein.AmbientIsotopic 𝕍 ∅ (range k) {p | (p.2 : ℂ) = 0}

/-- The knot `f` is a satellite of its companion `g`, a nontrivial knot: `f` is the image of a
satellite pattern under a tube of `g`.
The tube replaces a tubular neighbourhood of `g` by `V`, with the meridian `{z} × ∂D²` of
`g` bounding a disc in `V`. Every framing of the tube is allowed: the pattern absorbs the twist.
See more: purcell-hyperbolic-knot-theory, Definition 8.6, second paragraph (pdf p. 163).
See more: purcell-hyperbolic-knot-theory, Definition 8.6, second paragraph (continued) (pdf p. 164).
Catalogue: qt-def-satellite-pattern-and-companion-of-a-knot-in-s3. -/
def IsSatelliteOf (f g : Circle → 𝕊³) : Prop :=
  ¬IsUnknot g ∧
    ∃ (T : KnotTube g) (k : C(Circle, 𝕍)), IsSatellitePattern k ∧ ∀ z, f z = T.toFun (k z)

end SphereKnot
