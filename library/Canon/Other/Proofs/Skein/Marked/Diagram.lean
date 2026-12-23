import Canon.Other.Proofs.Manifold.Surface.Marked
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Curve diagrams and links on marked surfaces

A curve diagram on a marked surface is a finite family of immersed loops and of immersed arcs that
end at marked points, with simple transverse crossings. A link is a curve diagram with crossing
data, given by a height on the curves. Diagrams are compared by smooth families.

## Main definitions

* `Canon.MarkedSurface.CurveDiagram`, `Canon.MarkedSurface.CurveDiagram.IsIsotopic`;
* `Canon.MarkedSurface.Link`, `Canon.MarkedSurface.Link.IsOver`,
  `Canon.MarkedSurface.Link.IsHomotopic`;
* `Canon.MarkedSurface.CurveDiagram.IsUnion`, `Canon.MarkedSurface.Link.IsSuperposition`.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

/-- The parameters of a curve: the unit interval for an arc and the whole line, read modulo one,
for a loop. -/
def paramDomain (isArc : Bool) : Set ℝ := bif isArc then Icc 0 1 else univ

/-- The parameters of the interior of a curve. -/
def innerDomain (isArc : Bool) : Set ℝ := bif isArc then Ioo 0 1 else univ

/-- The velocity of a curve on a marked surface, in the preferred chart at the point. -/
def curveVelocityWithin (S : MarkedSurface) (isArc : Bool) (c : ℝ → S.carrier) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) c (paramDomain isArc) t (1 : ℝ)

/-- The two ends of an arc as parameters: `false` is the start and `true` is the end. -/
def endParam (b : Bool) : ℝ := bif b then 1 else 0

/-- The velocity of an arc at one of its ends, turned so that it points into the arc. -/
def endVelocity (S : MarkedSurface) (c : ℝ → S.carrier) (b : Bool) : EuclideanSpace ℝ (Fin 2) :=
  (bif b then (-1 : ℝ) else 1) • curveVelocityWithin S true c (endParam b)

/-- The conditions on the curves of a transverse multicurve: loops have period one; all curves
are smooth immersions; arcs end at marked points and leave a marked boundary point transversely
to the boundary; the interiors of the curves lie in the interior of the surface and avoid the
marked points; the crossings are transverse and between two strands only; the strands at a marked
point have different tangent directions. -/
def IsTransverseMulticurve (S : MarkedSurface) {n : ℕ} (isArc : Fin n → Bool)
    (curve : Fin n → ℝ → S.carrier) : Prop :=
  (∀ i, isArc i = false → Function.Periodic (curve i) 1) ∧
  (∀ i, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (curve i) (paramDomain (isArc i))) ∧
  (∀ i, ∀ t ∈ paramDomain (isArc i), curveVelocityWithin S (isArc i) (curve i) t ≠ 0) ∧
  (∀ i, isArc i = true → ∀ b, curve i (endParam b) ∈ S.marked ∧
    ((𝓡∂ 2).IsBoundaryPoint (curve i (endParam b)) → endVelocity S (curve i) b 0 ≠ 0)) ∧
  (∀ i, ∀ t ∈ innerDomain (isArc i),
    (𝓡∂ 2).IsInteriorPoint (curve i t) ∧ curve i t ∉ S.marked) ∧
  (∀ i j, ∀ s ∈ innerDomain (isArc i), ∀ t ∈ innerDomain (isArc j), curve i s = curve j t →
    ¬(i = j ∧ ∃ k : ℤ, t = s + k) →
    LinearIndependent ℝ ![curveVelocityWithin S (isArc i) (curve i) s,
      curveVelocityWithin S (isArc j) (curve j) t]) ∧
  (∀ i j k, ∀ r ∈ innerDomain (isArc i), ∀ s ∈ innerDomain (isArc j), ∀ t ∈ innerDomain (isArc k),
    curve i r = curve j s → curve j s = curve k t →
    (i = j ∧ ∃ m : ℤ, s = r + m) ∨ (j = k ∧ ∃ m : ℤ, t = s + m) ∨
      (i = k ∧ ∃ m : ℤ, t = r + m)) ∧
  (∀ i j, isArc i = true → isArc j = true → ∀ a b,
    curve i (endParam a) = curve j (endParam b) → ¬(i = j ∧ a = b) →
    ∀ r : ℝ, 0 < r → endVelocity S (curve i) a ≠ r • endVelocity S (curve j) b)

variable (S) in
/-- A curve diagram on a marked surface, also called a transverse multicurve: finitely many,
possibly no, curves, each an immersed loop or an immersed arc whose ends are marked points, with
simple transverse crossings in the interior and with distinct tangent directions at the marked
points.

-/
structure CurveDiagram where
  /-- The number of curves. -/
  numCurves : ℕ
  /-- Whether a curve is an arc; otherwise it is a loop. -/
  isArc : Fin numCurves → Bool
  /-- The parametrised curves. -/
  curve : Fin numCurves → ℝ → S.carrier
  /-- The curves form a transverse multicurve. -/
  isTransverse : IsTransverseMulticurve S isArc curve

namespace CurveDiagram

/-- The points of one curve of a diagram. -/
def component (D : CurveDiagram S) (i : Fin D.numCurves) : Set S.carrier :=
  D.curve i '' paramDomain (D.isArc i)

/-- The set of points of a diagram: the union of its curves.
-/
def image (D : CurveDiagram S) : Set S.carrier := ⋃ i, D.component i

/-- `u` is a direction of the strand of curve `i` at the parameter `t`: either direction at an
interior parameter, and the direction into the arc at an end. -/
def IsStrandDirection (D : CurveDiagram S) (i : Fin D.numCurves) (t : ℝ)
    (u : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ r : ℝ, r ≠ 0 ∧ (D.isArc i = true → (t = 0 → 0 < r) ∧ (t = 1 → r < 0)) ∧
    u = r • curveVelocityWithin S (D.isArc i) (D.curve i) t

/-- The directions at `x` of the strands of the diagram. -/
def directions (D : CurveDiagram S) (x : S.carrier) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {u | ∃ i, ∃ t ∈ paramDomain (D.isArc i), D.curve i t = x ∧ D.IsStrandDirection i t u}

/-- A smooth family of diagrams of the shape of `D`, starting at `D`. -/
def IsFamilyFrom (D : CurveDiagram S) (Φ : Fin D.numCurves → ℝ → ℝ → S.carrier) : Prop :=
  (∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ (fun p : ℝ × ℝ => Φ i p.1 p.2)
    (univ ×ˢ paramDomain (D.isArc i))) ∧
  (∀ s, IsTransverseMulticurve S D.isArc fun i => Φ i s) ∧
  ∀ i, EqOn (Φ i 0) (D.curve i) (paramDomain (D.isArc i))

/-- One step of an isotopy: a smooth family of diagrams starts at `D` and ends at a diagram with
the same points as `D'`. -/
def IsotopyStep (D D' : CurveDiagram S) : Prop :=
  ∃ Φ, D.IsFamilyFrom Φ ∧ ⋃ i, Φ i 1 '' paramDomain (D.isArc i) = D'.image

/-- Isotopy of curve diagrams: the equivalence relation generated by smooth families of diagrams,
during which crossings are neither created nor destroyed.

-/
def IsIsotopic (D D' : CurveDiagram S) : Prop := Relation.EqvGen IsotopyStep D D'

/-- `D` is the union of the diagrams `D₁` and `D₂`, which meet transversely.

-/
def IsUnion (D₁ D₂ D : CurveDiagram S) : Prop :=
  D.image = D₁.image ∪ D₂.image ∧ ∀ x, Disjoint (D₁.directions x) (D₂.directions x)

variable (S) in
/-- The diagram without curves. -/
protected def empty : CurveDiagram S where
  numCurves := 0
  isArc i := i.elim0
  curve i := i.elim0
  isTransverse := ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩

end CurveDiagram

/-- The ends of the arcs of a diagram, each given by a curve and the side of the end. -/
def CurveDiagram.ends (D : CurveDiagram S) : Finset (Fin D.numCurves × Bool) :=
  Finset.univ.filter fun a => D.isArc a.1 = true

variable (S) in
/-- A link on a marked surface: a curve diagram with crossing data. At a crossing one strand is
over the other; at a marked point one end of a strand is over, under or simultaneous with each
other end there, simultaneity being an equivalence and the classes being linearly ordered.

-/
structure Link extends CurveDiagram S where
  /-- The height along each curve. -/
  height : Fin numCurves → ℝ → ℝ
  /-- The height is continuous. -/
  continuous_height : ∀ i, Continuous (height i)
  /-- The height of a loop has period one. -/
  periodic_height : ∀ i, isArc i = false → Function.Periodic (height i) 1
  /-- The two strands at a crossing have different heights. -/
  height_ne : ∀ i j, ∀ s ∈ innerDomain (isArc i), ∀ t ∈ innerDomain (isArc j),
    curve i s = curve j t → ¬(i = j ∧ ∃ k : ℤ, t = s + k) → height i s ≠ height j t

namespace Link

/-- At the point `x` the strand with direction `u` passes over the strand with direction `w`. -/
def IsOver (L : Link S) (x : S.carrier) (u w : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ i, ∃ s ∈ paramDomain (L.isArc i), ∃ j, ∃ t ∈ paramDomain (L.isArc j),
    L.curve i s = x ∧ L.curve j t = x ∧ L.height j t < L.height i s ∧
    L.IsStrandDirection i s u ∧ L.IsStrandDirection j t w

/-- One step of a homotopy: a smooth family of diagrams with continuous heights, in which
crossing strands keep different heights and the comparisons at the marked points are constant,
starts at `L` and ends with the points and the crossing data of `L'`. -/
def HomotopyStep (L L' : Link S) : Prop :=
  ∃ Φ : ℝ → Link S, ∃ e : ∀ s, Fin L.numCurves ≃ Fin (Φ s).numCurves,
    (∀ s i, (Φ s).isArc (e s i) = L.isArc i) ∧
    (∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞
      (fun p : ℝ × ℝ => (Φ p.1).curve (e p.1 i) p.2) (univ ×ˢ paramDomain (L.isArc i))) ∧
    (∀ i, ContinuousOn (fun p : ℝ × ℝ => (Φ p.1).height (e p.1 i) p.2)
      (univ ×ˢ paramDomain (L.isArc i))) ∧
    (∀ s, ∀ a ∈ L.ends, ∀ b ∈ L.ends,
      L.curve a.1 (endParam a.2) = L.curve b.1 (endParam b.2) →
      ((Φ s).height (e s a.1) (endParam a.2) < (Φ s).height (e s b.1) (endParam b.2) ↔
        L.height a.1 (endParam a.2) < L.height b.1 (endParam b.2))) ∧
    (∀ i, EqOn ((Φ 0).curve (e 0 i)) (L.curve i) (paramDomain (L.isArc i))) ∧
    (∀ i, EqOn ((Φ 0).height (e 0 i)) (L.height i) (paramDomain (L.isArc i))) ∧
    (Φ 1).image = L'.image ∧ (Φ 1).IsOver = L'.IsOver

/-- Homotopy of links: the equivalence relation generated by homotopies through transverse
multicurves which do not change the crossing data.

-/
def IsHomotopic (L L' : Link S) : Prop := Relation.EqvGen HomotopyStep L L'

/-- `L` is the superposition of `X` over `Y`: it is their transverse union, every strand of `X`
is over every strand of `Y`, and the other crossing data are those of `X` and of `Y`.

-/
def IsSuperposition (X Y L : Link S) : Prop :=
  CurveDiagram.IsUnion X.toCurveDiagram Y.toCurveDiagram L.toCurveDiagram ∧
  ∀ x u w, L.IsOver x u w ↔
    X.IsOver x u w ∨ Y.IsOver x u w ∨ (u ∈ X.directions x ∧ w ∈ Y.directions x)

variable (S) in
/-- The link without curves. -/
protected def empty : Link S where
  toCurveDiagram := CurveDiagram.empty S
  height i := i.elim0
  continuous_height i := i.elim0
  periodic_height i := i.elim0
  height_ne i := i.elim0

end Link

end Canon.MarkedSurface
