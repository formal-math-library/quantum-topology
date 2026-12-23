/-
Relative skein modules of an oriented 3-manifold with marked points on its boundary.
-/
import Canon.Knot.SkeinTriple
import Canon.Manifold.PointsInward
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Relative skein modules

A skein construction fixes the extra structure of its links (an orientation, a framing, both or
neither), a ring of coefficients and the skein expressions: finite formal combinations of pictures
in the standard ball of `ℝ³`.  This file defines, for any such construction, the relative links
of a manifold `M` with marked points on the boundary and the relative skein module: the free
module on their isotopy classes divided by the expressions, applied to links that agree outside
a coordinate ball in the interior of `M`.

A link with its structure is compared with pictures through its figure: at each point of a curve,
the multiples of the velocity which the orientation allows, paired with the vectors which the
framing allows.  The figure forgets parametrisations, numberings, the length of a framing vector
and its component along the curve.

## Main definitions

* `Skein.RelativeLink I M σ inputs outputs ν`: the relative links with the structure `σ`.
* `Skein.RelativeLink.Isotopic`: ambient isotopy fixing the boundary and carrying the structure.
* `Skein.relativeSkeinModule o R σ rels inputs outputs ν`: the relative skein module, with the
  class `Skein.relativeSkeinModule.mk` of a link.
* `Skein.homflyptExpressions R v z`: the expressions of the HOMFLYPT construction.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Skein

/-- The extra structure carried by the links of a skein construction: whether they are oriented
and whether they are framed. -/
abbrev LinkStructure : Type := Bool × Bool

/-- The links with the structure `σ` are oriented. -/
abbrev LinkStructure.oriented (σ : LinkStructure) : Bool := σ.1

/-- The links with the structure `σ` are framed. -/
abbrev LinkStructure.framed (σ : LinkStructure) : Bool := σ.2

/-- Links that are oriented and not framed, as for the HOMFLYPT polynomial. -/
def LinkStructure.orientedOnly : LinkStructure := ⟨true, false⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]

/-- A figure in a manifold: a set of points with two tangent vectors. -/
abbrev LinkFigure (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] : Type _ :=
  Set (Σ x : M, TangentSpace I x × TangentSpace I x)

section

variable {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The figure of a curve with the structure `σ` at one of its points `x`, with velocity `v`
and framing vector `f`.  Its first vectors are the non-zero multiples of `v`, only the positive
ones for an oriented curve.  Its second vectors are all vectors for an unframed curve, and for a
framed one the vectors `a • f + b • v` with `a > 0`. -/
def pointFigure (σ : LinkStructure) (x : M) (v : TangentSpace I x)
    (f : σ.framed → TangentSpace I x) : LinkFigure I M :=
  {w | ∃ (c : ℝ) (u : TangentSpace I x), c ≠ 0 ∧ (σ.oriented → 0 < c) ∧
    (∀ h : σ.framed, ∃ a > (0 : ℝ), ∃ b : ℝ, u = a • f h + b • v) ∧ w = ⟨x, c • v, u⟩}

/-- The effect of a map on a point with two tangent vectors. -/
def mapFigurePoint {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H' N] (φ : M → N) (w : Σ x : M, TangentSpace I x × TangentSpace I x) :
    Σ y : N, TangentSpace J y × TangentSpace J y :=
  ⟨φ w.1, mfderiv I J φ w.1 w.2.1, mfderiv I J φ w.1 w.2.2⟩

end

/-- The figure of a family of curves of `ℝ³`, with framings `ν` if the structure is framed. -/
def pictureFigure (σ : LinkStructure) {n : ℕ} (γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3))
    (ν : σ.framed → Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) :
    LinkFigure (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  ⋃ (i : Fin n) (t : ℝ), pointFigure σ (γ i t) (deriv (γ i) t) fun h => ν h i t

/-- A relative link in `M` with the structure `σ`, for the marked points `inputs` and `outputs`
and the boundary framing `ν`.  It is made of `numLoops` closed components in the interior, which
form a link (`Knot.Link`), and of `numArcs` arcs `arc i : ℝ → M`, used on `[0, 1]` only.

* The arcs are smooth immersions, embedded and disjoint from each other and from the closed
  components, meet the boundary of `M` exactly at their ends, and are transverse to it there.
* The ends of the arcs are exactly the points of `inputs` and of `outputs`, each the end of one
  arc.  If the links are oriented, each arc runs from an input at `0` to an output at `1`; if
  not, only the union of the two sets matters.
* If the links are framed, each component carries a smooth vector field along it, nowhere
  tangent to it, equal at each marked point `x` to `ν x`, which is tangent to the boundary there.
  If they are not framed, there are no such fields and `ν` is not used.

See more: przytycki-skein-modules-handbook p.31
See more: przytycki-skein-modules-handbook p.14
Convention: wider than the source's framed links of Definition IX.7.8 and the oriented ones of Theorem IX.4.7: a structure is an orientation, a framing by a vector field, both or neither; links are smooth and transverse to the boundary, parametrised and numbered, which isotopy forgets; the manifold is any smooth one; boundary data with a vector zero or not tangent to the boundary admit no link. -/
structure RelativeLink (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] (σ : LinkStructure) (inputs outputs : Finset M)
    (ν : ∀ x : M, TangentSpace I x) where
  /-- The number of arcs. -/
  numArcs : ℕ
  /-- The number of closed components. -/
  numLoops : ℕ
  /-- The closed components. -/
  loops : Knot.Link I M numLoops
  /-- The arcs, parametrised by `[0, 1]`. -/
  arc : Fin numArcs → ℝ → M
  /-- The framing of the closed components. -/
  loopFraming : σ.framed → ∀ j t, TangentSpace I (loops j t)
  /-- The framing of the arcs. -/
  arcFraming : σ.framed → ∀ i t, TangentSpace I (arc i t)
  /-- The arcs are smooth. -/
  contMDiffOn_arc' (i : Fin numArcs) : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (arc i) (Icc 0 1)
  /-- The velocity of an arc vanishes nowhere. -/
  velocity_ne_zero' (i : Fin numArcs) :
    ∀ t ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) I (arc i) (Icc 0 1) t (1 : ℝ) ≠ 0
  /-- Distinct parameters give distinct points of the arcs. -/
  injective_arc' (i j : Fin numArcs) :
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, arc i s = arc j t → i = j ∧ s = t
  /-- The arcs miss the closed components. -/
  arc_ne_loop' (i : Fin numArcs) (j : Fin numLoops) :
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, arc i s ≠ loops j t
  /-- The closed components lie in the interior. -/
  loop_mem_interior' (j : Fin numLoops) (t : ℝ) : loops j t ∈ I.interior M
  /-- An arc meets the boundary exactly at its two ends. -/
  arc_mem_boundary_iff' (i : Fin numArcs) :
    ∀ t ∈ Icc (0 : ℝ) 1, arc i t ∈ I.boundary M ↔ t = 0 ∨ t = 1
  /-- An arc is not tangent to the boundary at its ends. -/
  transverse' (i : Fin numArcs) : ∀ t ∈ ({0, 1} : Set ℝ),
    mfderivWithin 𝓘(ℝ, ℝ) I (arc i) (Icc 0 1) t (1 : ℝ) ∉
      Manifold.boundaryTangentSpace I (arc i t)
  /-- The ends of the arcs are the marked points. -/
  range_ends' : range (fun i => arc i 0) ∪ range (fun i => arc i 1) = ↑inputs ∪ ↑outputs
  /-- Oriented arcs start at the inputs and stop at the outputs. -/
  range_oriented' : σ.oriented →
    range (fun i => arc i 0) = ↑inputs ∧ range (fun i => arc i 1) = ↑outputs
  /-- The framing of a closed component is smooth. -/
  contMDiff_loopFraming' (h : σ.framed) (j : Fin numLoops) :
    ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ fun t => (⟨loops j t, loopFraming h j t⟩ : TangentBundle I M)
  /-- The framing of a closed component is periodic. -/
  periodic_loopFraming' (h : σ.framed) (j : Fin numLoops) :
    Function.Periodic (fun t => (⟨loops j t, loopFraming h j t⟩ : TangentBundle I M))
      (2 * Real.pi)
  /-- The framing of a closed component is nowhere tangent to it. -/
  independent_loopFraming' (h : σ.framed) (j : Fin numLoops) (t : ℝ) :
    LinearIndependent ℝ
      ![mfderiv 𝓘(ℝ, ℝ) I (loops j) t (1 : ℝ), loopFraming h j t]
  /-- The framing of an arc is smooth. -/
  contMDiffOn_arcFraming' (h : σ.framed) (i : Fin numArcs) :
    ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun t => (⟨arc i t, arcFraming h i t⟩ : TangentBundle I M))
      (Icc 0 1)
  /-- The framing of an arc is nowhere tangent to it. -/
  independent_arcFraming' (h : σ.framed) (i : Fin numArcs) : ∀ t ∈ Icc (0 : ℝ) 1,
    LinearIndependent ℝ
      ![mfderivWithin 𝓘(ℝ, ℝ) I (arc i) (Icc 0 1) t (1 : ℝ), arcFraming h i t]
  /-- At a marked point the framing is the given vector, tangent to the boundary. -/
  arcFraming_end' (h : σ.framed) (i : Fin numArcs) : ∀ t ∈ ({0, 1} : Set ℝ),
    arcFraming h i t = ν (arc i t) ∧ ν (arc i t) ∈ Manifold.boundaryTangentSpace I (arc i t)

namespace RelativeLink

variable {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {σ : LinkStructure} {inputs outputs : Finset M}
  {ν : ∀ x : M, TangentSpace I x}

/-- The figure of a relative link: the figures of its curves at their points.  Its base points
form the link as a subset of `M`, and the vectors give its orientation and its framing. -/
def figure (T : RelativeLink I M σ inputs outputs ν) : LinkFigure I M :=
  (⋃ (i : Fin T.numArcs), ⋃ t ∈ Icc (0 : ℝ) 1,
      pointFigure σ (T.arc i t) (mfderivWithin 𝓘(ℝ, ℝ) I (T.arc i) (Icc 0 1) t (1 : ℝ))
        fun h => T.arcFraming h i t) ∪
    ⋃ (j : Fin T.numLoops) (t : ℝ),
      pointFigure σ (T.loops j t) (mfderiv 𝓘(ℝ, ℝ) I (T.loops j) t (1 : ℝ))
        fun h => T.loopFraming h j t

/-- The relative link `T'` is obtained from `T` by an ambient isotopy of `M` fixing the boundary:
a smooth family `Φ t` of diffeomorphisms of `M`, each of which fixes every boundary point, with
`Φ 0` the identity and with `Φ 1` carrying `T` with its structure onto `T'`. -/
def Isotopic (T T' : RelativeLink I M σ inputs outputs ν) : Prop :=
  ∃ Φ : ℝ → M → M, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => Φ p.1 p.2) ∧
    (∀ x, Φ 0 x = x) ∧ (∀ t, ∃ e : M ≃ₘ^∞⟮I, I⟯ M, ⇑e = Φ t) ∧
    (∀ t, ∀ x ∈ I.boundary M, Φ t x = x) ∧
    mapFigurePoint (Φ 1) '' T.figure = T'.figure

variable (I M σ inputs outputs ν) in
/-- The isotopy classes of relative links: the quotient by the equivalence relation generated by
`Skein.RelativeLink.Isotopic`. -/
def Class : Type _ :=
  Quot (Isotopic (I := I) (M := M) (σ := σ) (inputs := inputs) (outputs := outputs) (ν := ν))

/-- The isotopy class of a relative link. -/
def Class.of (T : RelativeLink I M σ inputs outputs ν) : Class I M σ inputs outputs ν :=
  Quot.mk _ T

/-- Inside the image under `φ` of the standard ball the relative link `T` is the image of the
picture `P`, with its structure. -/
def HasPicture (φ : EuclideanSpace ℝ (Fin 3) → M)
    (P : LinkFigure (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (T : RelativeLink I M σ inputs outputs ν) : Prop :=
  {w ∈ T.figure | w.1 ∈ φ '' standardBall} = mapFigurePoint φ '' {w ∈ P | w.1 ∈ standardBall}

/-- The relative links `T` and `T'` coincide, with their structures, outside the image under `φ`
of the standard ball. -/
def CoincideOutside (φ : EuclideanSpace ℝ (Fin 3) → M)
    (T T' : RelativeLink I M σ inputs outputs ν) : Prop :=
  {w ∈ T.figure | w.1 ∉ φ '' standardBall} = {w ∈ T'.figure | w.1 ∉ φ '' standardBall}

end RelativeLink

open RelativeLink

variable {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The skein expressions in the free module on the isotopy classes of relative links: for an
expression `∑ₖ rₖ Pₖ` of `rels` and an oriented coordinate ball, the sums `∑ₖ rₖ Tₖ` over relative
links `Tₖ` that show the pictures `Pₖ` in the ball and coincide outside it. -/
def relativeRelators (o : Manifold.Orientation I M) (R : Type*) [CommRing R] (σ : LinkStructure)
    (rels : Set (List (R × LinkFigure (𝓡 3) (EuclideanSpace ℝ (Fin 3)))))
    (inputs outputs : Finset M) (ν : ∀ x : M, TangentSpace I x) :
    Set (Class I M σ inputs outputs ν →₀ R) :=
  {x | ∃ e ∈ rels, ∃ φ : EuclideanSpace ℝ (Fin 3) → M, IsOrientedBall o φ ∧
    ∃ T : Fin e.length → RelativeLink I M σ inputs outputs ν,
      (∀ k, (T k).HasPicture φ (e.get k).2) ∧ (∀ k l, CoincideOutside φ (T k) (T l)) ∧
      x = ∑ k, Finsupp.single (Class.of (T k)) (e.get k).1}

/-- The relative skein module of the oriented manifold `M` with the marked points `inputs` and
`outputs`, for the construction given by a structure `σ` of links, a commutative ring `R` and
the skein expressions `rels`: the free `R`-module on the isotopy classes, relative to the
boundary, of the relative links, divided by the submodule generated by the expressions formed
from relative links that coincide outside a coordinate ball in the interior.

An expression is a list of coefficients and pictures in the standard ball of `ℝ³`; the module
for links without marked points is the absolute skein module of the construction.  The HOMFLYPT
module is the case `σ = LinkStructure.orientedOnly`, `rels = homflyptExpressions R v z`.

See more: przytycki-skein-modules-handbook p.31
See more: przytycki-sikora p.17
See more: przytycki-skein-modules-handbook p.14
See more: przytycki-skein-modules-handbook p.31
Convention: a construction is a structure (orientation, framing, both or neither) with a set of local expressions; `M` is oriented, as in the source, so that pictures are placed by oriented balls; it is any smooth manifold, balls existing in dimension three only; the module is zero when there is no link. -/
def relativeSkeinModule (o : Manifold.Orientation I M) (R : Type*) [CommRing R]
    (σ : LinkStructure) (rels : Set (List (R × LinkFigure (𝓡 3) (EuclideanSpace ℝ (Fin 3)))))
    (inputs outputs : Finset M) (ν : ∀ x : M, TangentSpace I x) : Type _ :=
  (Class I M σ inputs outputs ν →₀ R) ⧸
    Submodule.span R (relativeRelators o R σ rels inputs outputs ν)
deriving AddCommGroup, Module R

/-- The class of a relative link in the relative skein module. -/
def relativeSkeinModule.mk (o : Manifold.Orientation I M) (R : Type*) [CommRing R]
    {σ : LinkStructure} (rels : Set (List (R × LinkFigure (𝓡 3) (EuclideanSpace ℝ (Fin 3)))))
    {inputs outputs : Finset M} {ν : ∀ x : M, TangentSpace I x}
    (T : RelativeLink I M σ inputs outputs ν) :
    relativeSkeinModule o R σ rels inputs outputs ν :=
  Submodule.Quotient.mk (Finsupp.single (Class.of T) 1)

/-! ### The HOMFLYPT construction -/

/-- The upper strand (`up = true`) or the lower one of the smoothing of the standard crossing:
the curve of the plane `z = 0` with `x + y = s` and `y - x = ± Skein.smoothAbs s`, run through
in the direction of increasing `s`, which is the direction of both strands of the crossing. -/
def orientedSmoothingArc (up : Bool) (s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(s - bif up then smoothAbs s else -smoothAbs s) / 2,
    (s + bif up then smoothAbs s else -smoothAbs s) / 2, 0]

/-- The two strands of the standard positive crossing. -/
def positiveCrossing : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3) :=
  ![Knot.overArc, Knot.underArc]

/-- The two strands of the standard negative crossing: the reflection of the positive one in the
plane `z = 0`. -/
def negativeCrossing : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3) :=
  ![fun t => Knot.mirrorMap (Knot.overArc t), fun t => Knot.mirrorMap (Knot.underArc t)]

/-- The two strands of the oriented smoothing of the standard crossing. -/
def orientedSmoothing : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3) :=
  ![orientedSmoothingArc true, orientedSmoothingArc false]

/-- The figure of curves of `ℝ³` that are oriented and not framed. -/
def orientedPicture {n : ℕ} (γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) :
    LinkFigure (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  pictureFigure LinkStructure.orientedOnly γ fun h => absurd h Bool.false_ne_true

/-- The expressions of the HOMFLYPT construction: `v⁻¹ L₊ - v L₋ - z L₀`, and
`(v⁻¹ - v) L - z (L ⊔ O)` for an empty ball and a ball with a trivial knot. -/
def homflyptExpressions (R : Type*) [CommRing R] (v : Rˣ) (z : R) :
    Set (List (R × LinkFigure (𝓡 3) (EuclideanSpace ℝ (Fin 3)))) :=
  {[(((v⁻¹ : Rˣ) : R), orientedPicture positiveCrossing),
      (-(v : R), orientedPicture negativeCrossing), (-z, orientedPicture orientedSmoothing)],
    [(((v⁻¹ : Rˣ) : R) - v, ∅), (-z, orientedPicture fun _ : Fin 1 => Knot.unknot 0)]}

end Skein

end
