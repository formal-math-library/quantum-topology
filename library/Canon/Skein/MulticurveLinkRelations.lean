/-
The skein relations between links given by transverse multicurves.
-/
import Canon.Manifold.Orientation
import Canon.Skein.DiagramSkein
import Canon.Skein.MulticurveLink
import Canon.Skein.Muller.QuantumBracelet
import Mathlib.LinearAlgebra.Finsupp.Defs

/-!
# The skein relations of a marked surface

Muller presents the skein algebra of a marked surface by links, transverse multicurves with
crossing data, and four families of relations.  Two of them compare a link with others which are
the same outside a small disc: resolving a crossing, and merging two adjacent layers of ends at a
marked point.  The other two remove an unknot or kill a contractible arc.

A link is read off its set of points (`Skein.MulticurveLink.carrier`) and its layering: at each
point, which of two directions is at or above which (`Skein.MulticurveLink.Above`).  A local
picture is a family of paths in the plane with heights, seen through oriented coordinates.

## Main definitions

* `Skein.MulticurveLink.IsKauffmanTriple`: a link and its `A`- and `B`-resolutions at a crossing.
* `Skein.MulticurveLink.IsBoundaryMerge`: an end and a class of ends adjacent in height, merged.
* `Skein.MulticurveLink.IsUnknotRemoval`: a link and the same link without one unknot.
* `Skein.MulticurveLink.HasFreeContractibleArc`: a contractible arc meeting the rest at most at
  its marked point.
* `Skein.MulticurveLink.skeinRelations`: the relations in the free module on the classes of links.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein

open HomotopicMulticurves MullerSkein

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] {M : Set S}

namespace MulticurveLink

/-- The set of points of a link. -/
def carrier (L : MulticurveLink I M) : Set S :=
  ⋃ c ∈ L.curves, range c.toFun

open Classical in
/-- At the point `p` the vector `v` is a direction of the strand `a`: at a marked point the ray
along which the strand leaves, at another point either ray of its tangent line. -/
def HasDirection (L : MulticurveLink I M) (p : S) (a : L.curves × ℝ) (v : E) : Prop :=
  a ∈ multicurveStrands L.curves p ∧ v ≠ 0 ∧
    (SameRay ℝ v (a.1.1.outward a.2) ∨ (p ∉ M ∧ SameRay ℝ v (-(a.1.1.outward a.2))))

open Classical in
/-- At the point `p` the link has strands in the directions `v` and `w`, and the first is at or
above the second.  By transversality a direction belongs to one strand only. -/
def Above (L : MulticurveLink I M) (p : S) (v w : E) : Prop :=
  ∃ a b, L.HasDirection p a v ∧ L.HasDirection p b w ∧ L.Over a b

/-- The links `L` and `L'` coincide outside `U`: they have the same points there, with the same
layering. -/
def AgreeOff (L L' : MulticurveLink I M) (U : Set S) : Prop :=
  L.carrier \ U = L'.carrier \ U ∧ ∀ p ∉ U, ∀ v w, L.Above p v w ↔ L'.Above p v w

/-- Positively oriented smooth coordinates `e` on a part of the surface with values in the region
`R` of the complex plane (the whole plane, or the closed upper half-plane), whose image contains
the part in `R` of the closed disc of radius `2`. -/
def IsDiscChart (o : Manifold.Orientation I S) (R : Set ℂ) (e : PartialEquiv S ℂ) : Prop :=
  IsOpen e.source ∧ (∃ U, IsOpen U ∧ e.target = R ∩ U) ∧ Metric.closedBall 0 2 ∩ R ⊆ e.target ∧
    ContMDiffOn I 𝓘(ℝ, ℂ) ∞ e e.source ∧ ContMDiffOn 𝓘(ℝ, ℂ) I ∞ e.symm e.target ∧
    ∀ z ∈ e.target, IsQuantumBracelet.IsPositivePair (o.toFun (e.symm z))
      (mfderivWithin 𝓘(ℝ, ℂ) I e.symm e.target z (1 : ℂ))
      (mfderivWithin 𝓘(ℝ, ℂ) I e.symm e.target z Complex.I)

/-- In the coordinates `e` the link is the picture made of the paths `γ i` over the parameters
`D i`, at the heights `h i`: the points of the link are those of the paths, and of two passages
through one point one is at or above the other exactly when its height is at least the other's. -/
def HasPicture (L : MulticurveLink I M) (e : PartialEquiv S ℂ) {n : ℕ} (D : Fin n → Set ℝ)
    (γ : Fin n → ℝ → ℂ) (h : Fin n → ℝ → ℝ) : Prop :=
  e '' (L.carrier ∩ e.source) = (⋃ i, γ i '' D i) ∩ e.target ∧
    ∀ i j, ∀ t ∈ D i, ∀ u ∈ D j, γ i t = γ j u → γ i t ∈ e.target →
      (L.Above (e.symm (γ i t))
          (mfderivWithin 𝓘(ℝ, ℂ) I e.symm e.target (γ i t) (derivWithin (γ i) (D i) t))
          (mfderivWithin 𝓘(ℝ, ℂ) I e.symm e.target (γ i t) (derivWithin (γ j) (D j) u)) ↔
        h j u ≤ h i t)

/-- The crossing: the over strand along the first axis, the under strand along the second. -/
def crossingPath (i : Fin 2) (t : ℝ) : ℂ := if i = 0 then ⟨t, 0⟩ else ⟨0, t⟩

/-- The two arcs of the `A`-resolution of `crossingPath`.  They join the two quadrants, the first
and the third, which the over strand sweeps when it is turned counterclockwise. -/
def resolutionA (i : Fin 2) (t : ℝ) : ℂ :=
  if i = 0 then ⟨(t - SurfaceDiagram.roundedAbs t) / 2, (t + SurfaceDiagram.roundedAbs t) / 2⟩
  else ⟨(t + SurfaceDiagram.roundedAbs t) / 2, (t - SurfaceDiagram.roundedAbs t) / 2⟩

/-- The two arcs of the `B`-resolution of `crossingPath`. -/
def resolutionB (i : Fin 2) (t : ℝ) : ℂ :=
  if i = 0 then ⟨(SurfaceDiagram.roundedAbs t - t) / 2, (SurfaceDiagram.roundedAbs t + t) / 2⟩
  else ⟨(-SurfaceDiagram.roundedAbs t - t) / 2, (-SurfaceDiagram.roundedAbs t + t) / 2⟩

/-- The **Kauffman skein relation's** three links: `LA` and `LB` are the `A`-resolution and the
`B`-resolution of `L` at a crossing.  In positive coordinates about the crossing, in which the
over strand is the first axis and the under strand the second, they replace the two strands by
two strands which do not cross, and outside the coordinates nothing is changed.  The
`A`-resolution joins the corners swept by the over strand turned counterclockwise. -/
def IsKauffmanTriple (o : Manifold.Orientation I S) (L LA LB : MulticurveLink I M) : Prop :=
  ∃ e, IsDiscChart o univ e ∧ Disjoint e.source M ∧
    L.AgreeOff LA e.source ∧ L.AgreeOff LB e.source ∧
    L.HasPicture e (fun _ => univ) crossingPath (fun i _ => if i = 0 then 1 else 0) ∧
    LA.HasPicture e (fun _ => univ) resolutionA (fun _ _ => 0) ∧
    LB.HasPicture e (fun _ => univ) resolutionB (fun _ _ => 0)

/-- The vector `c` at `p` points into the surface, possibly along its boundary. -/
def IsInward (p : S) (c : E) : Prop :=
  ∀ᶠ ε in 𝓝[>] (0 : ℝ), extChartAt I p p + ε • c ∈ range I

/-- The ray `v` is **clockwise from** the ray `w` at the point `p` of the oriented surface: some
inward ray lies strictly between them, less than a half-turn counterclockwise from `v` and less
than a half-turn clockwise from `w`.  At a boundary point this orders the inward rays, the two
directions of the boundary included. -/
def IsClockwiseFrom (o : Manifold.Orientation I S) (p : S) (v w : E) : Prop :=
  ∃ c : E, IsInward (I := I) p c ∧ IsQuantumBracelet.IsPositivePair (o.toFun p) v c ∧
    IsQuantumBracelet.IsPositivePair (o.toFun p) c w

open Classical in
/-- The sum `Σ P_p(a, b)` over the strands `b` of `B`, where `P_p(a, b)` is `1` when the end `a`
is clockwise from the end `b` at `p` and `-1` when it is counterclockwise from it. -/
def clockwiseSum (L : MulticurveLink I M) (o : Manifold.Orientation I S) (p : S)
    (a : L.curves × ℝ) (B : Finset (L.curves × ℝ)) : ℤ :=
  ∑ b ∈ B, if IsClockwiseFrom o p (a.1.1.outward a.2) (b.1.1.outward b.2) then 1 else -1

open Classical in
/-- The **boundary skein relation's** two links: at the marked point `p` of the boundary the end
`a` of `L`, simultaneous with no other end, and a class `B` of simultaneous ends are adjacent in
height, `a` being immediately above `B` (`onTop`) or immediately below it, and in `L₀` the ends
in `a ∪ B` form one class; nothing else is changed.  The number `n` is the exponent of
`q ^ (1 / 2)` with which `L₀` is taken: `Σ P_p(a, b)` when `a` is on top, its negative otherwise. -/
def IsBoundaryMerge (o : Manifold.Orientation I S) (L L₀ : MulticurveLink I M) (n : ℤ) : Prop :=
  ∃ p ∈ M, p ∈ I.boundary S ∧ ∃ (a : L.curves × ℝ) (B : Finset (L.curves × ℝ)) (onTop : Bool),
    a ∈ multicurveStrands L.curves p ∧ B.Nonempty ∧ a ∉ B ∧
    (∀ b ∈ B, b ∈ multicurveStrands L.curves p ∧
      (if onTop then L.Over a b ∧ ¬L.Over b a else L.Over b a ∧ ¬L.Over a b)) ∧
    (∀ b ∈ B, ∀ x ∈ multicurveStrands L.curves p, x ∈ B ↔ L.Over x b ∧ L.Over b x) ∧
    (∀ x ∈ multicurveStrands L.curves p, x ≠ a →
      ¬(L.Over x a ∧ L.Over a x) ∧
        (x ∉ B → ∀ b ∈ B, (L.Over x a ↔ L.Over x b) ∧ (L.Over a x ↔ L.Over b x))) ∧
    L₀.carrier = L.carrier ∧ L.AgreeOff L₀ {p} ∧
    (∀ v w, L₀.Above p v w ↔ L.Above p v w ∨
      ∃ x y, x ∈ insert a B ∧ y ∈ insert a B ∧ L.HasDirection p x v ∧ L.HasDirection p y w) ∧
    n = if onTop then L.clockwiseSum o p a B else -L.clockwiseSum o p a B

/-- The **value of the unknot**: `L` is the disjoint union of `L'` and an unknot, a loop which does
not cross itself or any other curve and bounds a disc. -/
def IsUnknotRemoval (L L' : MulticurveLink I M) : Prop :=
  ∃ c ∈ L.curves, c.IsUnknot ∧ (∀ d ∈ L.curves, d ≠ c → Disjoint (range d.toFun) (range c.toFun)) ∧
    L'.carrier = L.carrier \ range c.toFun ∧ L.AgreeOff L' (range c.toFun)

/-- The **value of a contractible arc**: `L` has a contractible arc which meets the rest of the
link at most at its marked point; other ends may lie there, at any heights. -/
def HasFreeContractibleArc (L : MulticurveLink I M) : Prop :=
  ∃ c ∈ L.curves, c.IsContractibleArc ∧
    ∀ d ∈ L.curves, d ≠ c → range c.toFun ∩ range d.toFun ⊆ {c.toFun 0}

variable (I M) in
/-- The **Kauffman bracket skein relations** of a marked surface, as elements `l - r` of the free
module on the classes of links over a commutative ring with the unit `v = q ^ (1 / 2)`:
`L = q L_A + q⁻¹ L_B` at a crossing, `L = q ^ (± Σ P_p(a, b) / 2) L₀` at a marked point,
`L ⊔ O = -(q² + q⁻²) L` for an unknot `O`, and `L = 0` for a free contractible arc.

See more: muller-skein-cluster-marked-surfaces p.10
See more: muller-skein-cluster-marked-surfaces p.10
Convention: any commutative ring with a chosen unit v for q^(1/2), the source's being Laurent polynomials in it; any smooth oriented surface with corners and any set M of points, the boundary relation being imposed at points of M on the boundary; a crossing is resolved in coordinates avoiding M. -/
def skeinRelations (o : Manifold.Orientation I S) (R : Type*) [CommRing R] (v : Rˣ) :
    Set (MulticurveLinkClass I M →₀ R) :=
  {x | ∃ L LA LB, IsKauffmanTriple o L LA LB ∧
    x = .single (.mk L) 1 - .single (.mk LA) ↑(v ^ 2) - .single (.mk LB) ↑(v⁻¹ ^ 2)} ∪
  {x | ∃ L L₀ n, IsBoundaryMerge o L L₀ n ∧
    x = .single (.mk L) 1 - .single (.mk L₀) ↑(v ^ n)} ∪
  {x | ∃ L L', IsUnknotRemoval L L' ∧
    x = .single (.mk L) 1 + .single (.mk L') (↑(v ^ 4) + ↑(v⁻¹ ^ 4))} ∪
  {x | ∃ L, HasFreeContractibleArc L ∧ x = .single (.mk L) 1}

end MulticurveLink

end Skein
