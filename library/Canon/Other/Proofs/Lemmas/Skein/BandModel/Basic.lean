import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Manifold.StandardOrientation
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Topology.Homotopy.Path

/-!
# Graphs of squares and bands in a surface

A band graph in an oriented surface consists of finitely many disjoint embedded squares joined by
finitely many disjoint embedded bands. Near each end a band is a strip of the chart of its square,
leaving through the middle of one of the four sides.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Skein.BandModel

/-- The model plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The rotations of the plane by quarter turns. -/
def quarterTurn (k : Fin 4) (p : Plane) : Plane :=
  ![!₂[p 0, p 1], !₂[-p 1, p 0], !₂[-p 0, -p 1], !₂[p 1, -p 0]] k

/-- The open box around a vertex on which its chart is given. -/
def vertexBox : Set Plane := {p | ∀ i, |p i| < 3}

/-- The closed square of a vertex. -/
def vertexSquare : Set Plane := {p | ∀ i, |p i| ≤ 1}

/-- The rectangle on which a band of the given length is given. -/
def bandBox (l : ℝ) : Set Plane := {p | -(1 / 2) < p 0 ∧ p 0 < l + 1 / 2 ∧ |p 1| < 1}

/-- The box of a vertex is open. -/
lemma isOpen_vertexBox : IsOpen vertexBox := by
  simp only [vertexBox, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const

/-- The rectangle of a band is open. -/
lemma isOpen_bandBox (L : ℝ) : IsOpen (bandBox L) :=
  show IsOpen ({p : Plane | -(1 / 2) < p 0} ∩ ({p | p 0 < L + 1 / 2} ∩ {p | |p 1| < 1})) from
  ((isOpen_lt continuous_const (by fun_prop)).inter
    ((isOpen_lt (by fun_prop) continuous_const).inter
      (isOpen_lt (by fun_prop) continuous_const)))

/-- The point of a vertex chart met at the start of a band leaving by the side `k`, with
`p 0` measured outwards from that side and `p 1` across. -/
def outPort (k : Fin 4) (w : ℝ) (p : Plane) : Plane := quarterTurn k !₂[1 + p 0, w * p 1]

/-- The point of a vertex chart met at the end of a band of length `l` arriving by the side `k`. -/
def inPort (k : Fin 4) (w l : ℝ) (p : Plane) : Plane := quarterTurn k !₂[1 + (l - p 0), -(w * p 1)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]

/-- A smooth injective map of a plane region into the interior of the surface which preserves the
orientations, that of the plane being standard. -/
structure IsPositivePatch (o : ManifoldOrientation I F) (s : Set Plane) (f : Plane → F) : Prop where
  smooth : ContMDiffOn (𝓡 2) I ∞ f s
  injOn : InjOn f s
  mapsTo : MapsTo f s (I.interior F)
  positive : ∀ p ∈ s, PreservesOrientationAt (standardOrientation 2) o f p

variable (F) in
/-- The data of squares and bands, before the conditions are imposed. -/
structure BandData where
  /-- The number of squares. -/
  numVertices : ℕ
  /-- The number of bands. -/
  numEdges : ℕ
  /-- The chart of a square. -/
  disc : Fin numVertices → Plane → F
  /-- The chart of a band. -/
  band : Fin numEdges → Plane → F
  /-- The square at which a band starts. -/
  src : Fin numEdges → Fin numVertices
  /-- The square at which a band ends. -/
  tgt : Fin numEdges → Fin numVertices
  /-- The side by which a band leaves its first square. -/
  srcSide : Fin numEdges → Fin 4
  /-- The side by which a band enters its last square. -/
  tgtSide : Fin numEdges → Fin 4
  /-- The half width of the ports. -/
  width : ℝ
  /-- The length of a band. -/
  length : Fin numEdges → ℝ

/-- A band graph: the squares are disjoint positive patches, the bands are disjoint positive
patches that are straight strips of the square charts near their ends and meet the squares nowhere
else. -/
structure IsBandGraph (o : ManifoldOrientation I F) (G : BandData F) : Prop where
  width_pos : 0 < G.width
  width_le : G.width ≤ 1 / 2
  one_le_length : ∀ e, 1 ≤ G.length e
  disc_patch : ∀ v, IsPositivePatch o vertexBox (G.disc v)
  disc_disjoint : Pairwise fun v v' => Disjoint (G.disc v '' vertexBox) (G.disc v' '' vertexBox)
  band_patch : ∀ e, IsPositivePatch o (bandBox (G.length e)) (G.band e)
  band_disjoint : Pairwise fun e e' =>
    Disjoint (G.band e '' bandBox (G.length e)) (G.band e' '' bandBox (G.length e'))
  band_start : ∀ e, ∀ p ∈ bandBox (G.length e), p 0 < 1 / 2 →
    G.band e p = G.disc (G.src e) (outPort (G.srcSide e) G.width p)
  band_end : ∀ e, ∀ p ∈ bandBox (G.length e), G.length e - 1 / 2 < p 0 →
    G.band e p = G.disc (G.tgt e) (inPort (G.tgtSide e) G.width (G.length e) p)
  band_square : ∀ e v, ∀ p ∈ bandBox (G.length e), G.band e p ∈ G.disc v '' vertexSquare →
    (p 0 ≤ 0 ∧ v = G.src e) ∨ (G.length e ≤ p 0 ∧ v = G.tgt e)

namespace BandData

variable (G : BandData F)

/-- The middle point of a square. -/
def center (v : Fin G.numVertices) : F := G.disc v 0

/-- A point of the middle line of the band `e` continued by straight segments to the middle points
of its two squares, parametrised by `t ∈ [-1, l + 1]`. -/
def edgePoint (e : Fin G.numEdges) (t : ℝ) : F :=
  if t < 0 then G.disc (G.src e) (quarterTurn (G.srcSide e) !₂[1 + t, 0])
  else if t ≤ G.length e then G.band e !₂[t, 0]
  else G.disc (G.tgt e) (quarterTurn (G.tgtSide e) !₂[1 + (G.length e - t), 0])

/-- `γ` follows the edges of a walk: it is homotopic to their concatenation, each edge being any
path that runs through the points `edgePoint` at affine speed. -/
inductive Follows : {v w : Fin G.numVertices} → Path (G.center v) (G.center w) → Prop
  | refl {v : Fin G.numVertices} (γ : Path (G.center v) (G.center v))
      (h : γ.Homotopic (Path.refl _)) : Follows γ
  | edge (e : Fin G.numEdges) (γ : Path (G.center (G.src e)) (G.center (G.tgt e)))
      (h : ∀ t : unitInterval, γ t = G.edgePoint e (-1 + (G.length e + 2) * t)) : Follows γ
  | symm {v w : Fin G.numVertices} {γ : Path (G.center v) (G.center w)} (h : Follows γ) :
      Follows γ.symm
  | trans {u v w : Fin G.numVertices} {γ : Path (G.center u) (G.center v)}
      {δ : Path (G.center v) (G.center w)} {ε : Path (G.center u) (G.center w)}
      (hγ : Follows γ) (hδ : Follows δ) (h : ε.Homotopic (γ.trans δ)) : Follows ε

end BandData

/-- The band graph carries the fundamental group: every loop at the middle point of the square `v`
follows the edges. -/
def CarriesLoops (G : BandData F) (v : Fin G.numVertices) : Prop :=
  ∀ γ : Path (G.center v) (G.center v), G.Follows γ

end Canon.Skein.BandModel
