import Canon.Other.Proofs.Manifold.TopologicalOrientation
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Algebra.Ring.Periodic

/-!
# Simple closed curves and simple diagrams on a surface

A simple closed curve is given by a parameter `γ : ℝ → F` of period one. A simple diagram is a
finite family of pairwise disjoint simple closed curves, none of which bounds a disc. Its isotopy
class is a multicurve; these index the usual basis of the Kauffman bracket skein module of the
thickened surface.

All notions are stated for a manifold `F` with a model with corners `I`; they are meant for
surfaces.
-/

open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]

/-- A simple closed curve in `F`, as a smooth embedding of the circle: a smooth immersion `ℝ → F`
of period `1` which is injective modulo the period. The point set of the curve is its range.



-/
structure SimpleClosedCurve (I : ModelWithCorners ℝ E H) (F : Type*) [TopologicalSpace F]
    [ChartedSpace H F] where
  /-- The parameter. -/
  toFun : ℝ → F
  /-- The parameter is smooth. -/
  contMDiff_toFun : ContMDiff 𝓘(ℝ, ℝ) I ∞ toFun
  /-- The parameter has period one. -/
  periodic : Function.Periodic toFun 1
  /-- Two parameters with the same image differ by an integer. -/
  injective_mod : ∀ s t, toFun s = toFun t → ∃ n : ℤ, t = s + n
  /-- The velocity vanishes nowhere. -/
  immersion : ∀ t, mfderiv 𝓘(ℝ, ℝ) I toFun t (1 : ℝ) ≠ 0

namespace SimpleClosedCurve

variable {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- A simple closed curve is used as the function parametrising it. -/
instance : CoeFun (SimpleClosedCurve I F) fun _ => ℝ → F := ⟨toFun⟩

/-- The set of points on the curve. -/
def range (γ : SimpleClosedCurve I F) : Set F := Set.range γ.toFun

/-- The velocity of the curve at the parameter `t`, as a vector of the model space. -/
noncomputable def velocity (γ : SimpleClosedCurve I F) (t : ℝ) : E :=
  mfderiv 𝓘(ℝ, ℝ) I γ.toFun t (1 : ℝ)

/-- `γ` and `δ` are isotopic as unoriented curves: a smooth family of simple closed curves starts
at `γ` and ends at a curve with the same points as `δ`.



-/
def IsIsotopic (γ δ : SimpleClosedCurve I F) : Prop :=
  ∃ Φ : ℝ → SimpleClosedCurve I F,
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞ (fun p : ℝ × ℝ => Φ p.1 p.2) ∧
      (Φ 0).toFun = γ.toFun ∧ (Φ 1).range = δ.range

/-- The curve bounds a disc in `F`: it is the image of the boundary circle under an embedding of
the closed unit disc. Such a curve is called trivial.



-/
def BoundsDisc (γ : SimpleClosedCurve I F) : Prop :=
  ∃ f : Metric.closedBall (0 : ℂ) 1 → F,
    Topology.IsEmbedding f ∧ f '' {z | ‖(z : ℂ)‖ = 1} = γ.range

/-- Two curves together bound an annulus in `F`: they are the images of the two boundary circles
under an embedding of the closed annulus `Circle × [0, 1]`.

-/
def CoboundAnnulus (γ δ : SimpleClosedCurve I F) : Prop :=
  ∃ f : Circle × unitInterval → F, Topology.IsEmbedding f ∧
    f '' {p | p.2 = 0} = γ.range ∧ f '' {p | p.2 = 1} = δ.range

/-- A peripheral loop: a curve bounding a once-punctured disc that runs out to a puncture, that is,
the image of the unit circle under a closed embedding of the punctured closed unit disc.



-/
def IsPeripheral (γ : SimpleClosedCurve I F) : Prop :=
  ∃ f : {z : ℂ // z ≠ 0 ∧ ‖z‖ ≤ 1} → F,
    Topology.IsClosedEmbedding f ∧ f '' {z | ‖(z : ℂ)‖ = 1} = γ.range

/-- A peripheral loop around a given puncture, for `F` an open subset `U` of a surface `S`: the
curve bounds a disc in `S` whose only point outside `U` is `v`.



-/
def IsPeripheralAt {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
    {U : TopologicalSpace.Opens S} (γ : SimpleClosedCurve I U) (v : S) : Prop :=
  ∃ f : Metric.closedBall (0 : ℂ) 1 → S, Topology.IsEmbedding f ∧
    f '' {z | ‖(z : ℂ)‖ = 1} = Subtype.val '' γ.range ∧ Set.range f \ U = {v}

/-- Two curves are transverse: at every common point their velocities span the tangent space. On
a surface this says that they are linearly independent; in higher dimensions it says that the
curves are disjoint.

-/
def IsTransverse (γ δ : SimpleClosedCurve I F) : Prop :=
  ∀ s t, γ s = δ t → Submodule.span ℝ {γ.velocity s, δ.velocity t} = ⊤

end SimpleClosedCurve

/-- A simple diagram on `F`: finitely many pairwise disjoint simple closed curves, none bounding a
disc. The empty diagram is allowed.



-/
structure SimpleDiagram (I : ModelWithCorners ℝ E H) (F : Type*) [TopologicalSpace F]
    [ChartedSpace H F] where
  /-- The number of components. -/
  numComponents : ℕ
  /-- The components. -/
  component : Fin numComponents → SimpleClosedCurve I F
  /-- Distinct components are disjoint. -/
  disjoint : Pairwise fun i j => Disjoint (component i).range (component j).range
  /-- No component bounds a disc. -/
  not_boundsDisc : ∀ i, ¬(component i).BoundsDisc

namespace SimpleDiagram

variable {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- The set of points of the diagram. -/
def support (D : SimpleDiagram I F) : Set F := ⋃ i, (D.component i).range

/-- The diagram without components. -/
def empty (I : ModelWithCorners ℝ E H) (F : Type*) [TopologicalSpace F] [ChartedSpace H F] :
    SimpleDiagram I F where
  numComponents := 0
  component := Fin.elim0
  disjoint i := i.elim0
  not_boundsDisc i := i.elim0

/-- Isotopy of simple diagrams: a smooth family of families of disjoint simple closed curves
starts at `D` and ends at a family with the same points as `D'`.



-/
def IsIsotopic (D D' : SimpleDiagram I F) : Prop :=
  ∃ Φ : Fin D.numComponents → ℝ → SimpleClosedCurve I F,
    (∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞ fun p : ℝ × ℝ => Φ i p.1 p.2) ∧
      (∀ s, Pairwise fun i j => Disjoint (Φ i s).range (Φ j s).range) ∧
      (∀ i, (Φ i 0).toFun = (D.component i).toFun) ∧ ⋃ i, (Φ i 1).range = D'.support

/-- A simple diagram is primitive when no two of its components bound an annulus together.

-/
def IsPrimitive (D : SimpleDiagram I F) : Prop :=
  Pairwise fun i j => ¬(D.component i).CoboundAnnulus (D.component j)

/-- A simple diagram is even when every simple closed curve transverse to all its components
meets it in an even number of points.



-/
def IsEven (D : SimpleDiagram I F) : Prop :=
  ∀ β : SimpleClosedCurve I F, (∀ i, (D.component i).IsTransverse β) →
    Even (D.support ∩ β.range).ncard

end SimpleDiagram

/-- A multicurve: an isotopy class of simple diagrams, the empty one included. It is a collection
of closed curves; the arcs that end on marked boundary intervals of a marked surface do not occur.

-/
def Multicurve (I : ModelWithCorners ℝ E H) (F : Type*) [TopologicalSpace F] [ChartedSpace H F] :=
  Quot (SimpleDiagram.IsIsotopic (I := I) (F := F))

namespace Multicurve

variable {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- The multicurve of a simple diagram, its isotopy class; parallel components are all kept.

-/
def mk (D : SimpleDiagram I F) : Multicurve I F := Quot.mk _ D

end Multicurve

/-- A surface of finite type: a two-dimensional manifold homeomorphic to a connected closed
orientable surface with finitely many points removed. In particular it has no boundary.



-/
def IsFiniteTypeSurface (I : ModelWithCorners ℝ E H) (F : Type*) [TopologicalSpace F]
    [ChartedSpace H F] : Prop :=
  Module.finrank ℝ E = 2 ∧
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) S),
      CompactSpace S ∧ T2Space S ∧ ConnectedSpace S ∧ IsOrientableManifold 2 S ∧
        ∃ V : Finset S, Nonempty (F ≃ₜ ((V : Set S)ᶜ : Set S))

end Canon
