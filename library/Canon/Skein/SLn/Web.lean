/-
Framed oriented n-webs in a thickened surface and their isotopy.
-/
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Logic.Relation
import Mathlib.Topology.Connected.Basic

/-!
# `n`-webs in a thickened surface

An `n`-web over a surface `S` is a framed oriented graph in `S × ℝ` made of circles and edges,
whose ends are either end points on the walls `∂S × ℝ`, each with a state, or `n`-valent sinks
and sources in the interior.

A web is presented by parametrised circles and edges each of which carries
a framing, and is recorded by what does not depend on the parametrisation: the set of its
oriented framed points, the set of its vertices and the sets of its end points with each state.
An oriented framed point is a point of the web with the direction of an edge through it and the
framing there, both up to positive factors, the framing also up to multiples of the direction.

The half-edges at a vertex are rigid: their directions, seen along the framing, point in
different directions, and their cyclic order is the one that they have in this view, counter
clockwise seen from the tip of the framing.

## Main definitions

* `Skein.IsWebParam n c e`: the circles `c` and edges `e` parametrise an `n`-web.
* `Skein.webFrames`, `Skein.webVertices`, `Skein.webStates`: what they record.
* `Skein.FramedWeb I S n`: the type of stated `n`-webs.
* `Skein.FramedWeb.Isotopic`: isotopy of `n`-webs.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

section FramedPoints

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (J : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]

/-- A point of `M` with two tangent vectors there: the direction and the framing of a framed
oriented curve at the point. -/
abbrev TangentPair : Type _ :=
  Σ p : M, TangentSpace J p × TangentSpace J p

variable {J M}

/-- The velocity, at the time `t`, of the base curve of a path `F` of tangent vectors, seen as a
curve on the set `s` of times. -/
def curveVelocity (F : ℝ → TangentBundle J M) (s : Set ℝ) (t : ℝ) :
    TangentSpace J (F t).proj :=
  mfderivWithin 𝓘(ℝ, ℝ) J (fun t => (F t).proj) s t (1 : ℝ)

/-- The oriented framed points of the framed curve `F` on the set `s` of times: its points, each
with every positive multiple of the velocity and every combination of the framing and the
velocity in which the framing has a positive coefficient. -/
def framedPoints (F : ℝ → TangentBundle J M) (s : Set ℝ) : Set (TangentPair J M) :=
  {x | ∃ t ∈ s, ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧
    x = ⟨(F t).proj, a • curveVelocity F s t, b • (F t).2 + c • curveVelocity F s t⟩}

/-- The pairs of tangent vectors of `A` with the direction reversed. -/
def reverseDirection (A : Set (TangentPair J M)) : Set (TangentPair J M) :=
  {x | ⟨x.1, -x.2.1, x.2.2⟩ ∈ A}

/-- The pairs of tangent vectors at the points of `B`. -/
def pairsOver (B : Set M) : Set (TangentPair J M) :=
  {x | x.1 ∈ B}

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N]

/-- The map that a map `φ` of manifolds induces on pairs of tangent vectors at a point, by its
differential. -/
def tangentPairMap (φ : M → N) (x : TangentPair J M) : TangentPair J' N :=
  ⟨φ x.1, mfderiv J J' φ x.1 x.2.1, mfderiv J J' φ x.1 x.2.2⟩

end FramedPoints

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {nC nE : ℕ}

/-- The time of an end of an edge: `0` for the tail, `false`, and `1` for the head, `true`. -/
def endTime : Bool → ℝ
  | false => 0
  | true => 1

/-- The point of an end of one of the framed edges `e`, with the framing there. -/
def endFrame (e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) (x : Fin nE × Bool) :
    TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) :=
  e x.1 (endTime x.2)

/-- The framing at an end of an edge, read in the model space. -/
def endFraming (e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) (x : Fin nE × Bool) :
    E × ℝ :=
  (endFrame e x).2

/-- The velocity of an edge at one of its ends, read in the model space. -/
def endVelocity (e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) (x : Fin nE × Bool) :
    E × ℝ :=
  curveVelocity (e x.1) (Icc 0 1) (endTime x.2)

/-- The framed curve `F` is regular on the set `s` of times: its base curve is smooth, its framing
is continuous, and the framing is at each time linearly independent of the velocity. -/
def IsFramedCurve (F : ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) (s : Set ℝ) : Prop :=
  ContMDiffOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (fun t => (F t).proj) s ∧ ContinuousOn F s ∧
    ∀ t ∈ s, LinearIndependent ℝ ![curveVelocity F s t, (F t).2]

/-- The circles `c i` and edges `e j` parametrise an `n`-web, edges by `[0, 1]` from tail to head,
each being a path of tangent vectors whose base points trace the curve and whose vectors are the
framing.

* Every circle and every edge is a regular framed curve, the circles of period `1`, in the
  interior of `S × ℝ`; edges are in the interior except possibly at their ends.
* The circles and edges are embedded and disjoint, except that ends of edges may coincide in the
  interior.
* An end over the boundary of `S` has upward vertical framing, and two of them on one wall have
  different heights.
* An end in the interior is a vertex: exactly `n` ends lie there, all heads or all tails, with
  the same framing, and no two of the velocities there agree up to a positive factor and a
  multiple of the framing. -/
def IsWebParam (n : ℕ) (c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) : Prop :=
  (∀ i, IsFramedCurve (c i) univ ∧ (∀ t, c i (t + 1) = c i t) ∧
    ∀ t, (c i t).proj.1 ∈ I.interior S) ∧
  (∀ j, IsFramedCurve (e j) (Icc 0 1) ∧
    ∀ t ∈ Ioo (0 : ℝ) 1, (e j t).proj.1 ∈ I.interior S) ∧
  (∀ i i' t t', (c i t).proj = (c i' t').proj → i = i' ∧ ∃ k : ℤ, t' = t + k) ∧
  (∀ i j t, ∀ t' ∈ Icc (0 : ℝ) 1, (c i t).proj ≠ (e j t').proj) ∧
  (∀ j j', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
    (e j t).proj = (e j' t').proj →
      (j = j' ∧ t = t') ∨ ((t = 0 ∨ t = 1) ∧ (t' = 0 ∨ t' = 1) ∧
        (e j t).proj.1 ∈ I.interior S)) ∧
  (∀ x, (endFrame e x).proj.1 ∈ I.boundary S →
    ∃ r : ℝ, 0 < r ∧ endFraming e x = (0, r)) ∧
  (∀ x y, (endFrame e x).proj.1 ∈ I.boundary S → (endFrame e y).proj.1 ∈ I.boundary S →
    connectedComponentIn (I.boundary S) (endFrame e x).proj.1 =
      connectedComponentIn (I.boundary S) (endFrame e y).proj.1 →
    (endFrame e x).proj.2 = (endFrame e y).proj.2 → x = y) ∧
  ∀ x, (endFrame e x).proj.1 ∈ I.interior S →
    {y | (endFrame e y).proj = (endFrame e x).proj}.ncard = n ∧
    ∀ y, (endFrame e y).proj = (endFrame e x).proj →
      y.2 = x.2 ∧ endFrame e y = endFrame e x ∧
        (y = x ∨ ∀ a r : ℝ, 0 < a →
          endVelocity e y ≠ a • endVelocity e x + r • endFraming e x)

/-- The oriented framed points of the circles `c` and the edges `e`. -/
def webFrames (c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) :
    Set (TangentPair (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) :=
  (⋃ i, framedPoints (c i) univ) ∪ ⋃ j, framedPoints (e j) (Icc 0 1)

/-- The vertices of the edges `e`: their ends in the interior. -/
def webVertices (e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) : Set (S × ℝ) :=
  {p | p.1 ∈ I.interior S ∧ ∃ x, (endFrame e x).proj = p}

/-- The end points with the state `k` of the edges `e`, whose ends have the states `s`: the ends
over the boundary with this state.  States of ends at vertices play no part. -/
def webStates {n : ℕ} (e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (s : Fin nE → Bool → Fin n) (k : Fin n) : Set (S × ℝ) :=
  {p | p.1 ∈ I.boundary S ∧ ∃ x, (endFrame e x).proj = p ∧ s x.1 x.2 = k}

variable (I S)

/-- A **stated `n`-web** over the surface `S`: an `n`-web in the thickened surface `S × ℝ` together
with a state, a map from its end points to `n` states.  These webs span the skein module that the
source spans by its own `n`-webs, in the position of its diagrams
(`Skein.OrderedWeb.exists_linearEquiv_statedSLnSkein`).  The half-edges at a vertex stay apart
during an isotopy, as the bands at a disc do in Sikora's `n`-webs (sikora-skein-theory-su p.3); if
they could pass over each other, then for `n ≥ 2` and a surface with boundary the module of the
source would be zero over every field in which a full twist does not have the value `1`
(`Skein.OrderedWeb.subsingleton_quotient_isotopic_univ`).  With half-edges that stay apart the
module of the monogon is the ring of coefficients, as in the source
(`Skein.StatedSLnSkein.bijective_algebraMap_halfPlane`).

Up to isotopy these are the stated `n`-webs of the source, in which the half-edges at every vertex
carry a cyclic order as a datum of its own: `Skein.OrderedWeb.exists_equiv_isotopyClasses` is a
bijection of the isotopy classes that keeps end points, heights and states.  It takes the webs of
the source in the position of its diagrams, where the half-edges leave counterclockwise in their
order; every web of the source can be brought into this position, with the same end points and
states (`Skein.OrderedWeb.exists_isotopic_isCounterclockwise`).  Isotopy through all webs, word for
word as in the source, lets half-edges pass over each other; it is coarser, for it takes away a
crossing in front of a vertex (`Skein.WebPicture.exists_isotopic_not_isotopic`) and, over every
surface, a full twist of the framing (`Skein.OrderedWeb.exists_isotopic_univ_twist`).

A web is a finite union of oriented circles and of a finite directed graph all of whose vertices are
end points on the walls `∂S × ℝ` or `n`-valent sinks and sources in the interior, with a framing,
transversal to every edge and to all edges at a vertex, upward vertical at the end points, with
distinct heights of the end points on each wall, and with a state in `Fin n` at every end point,
`k : Fin n` standing for the state `k + 1` of the source.  The half-edges at a vertex leave in
different directions modulo the framing.  Over an oriented surface the tangent space of the
thickening modulo the framing is an oriented plane, in which these directions are cyclically
ordered.  A web is recorded by its oriented framed points, its vertices and its end points with each
state; these must be those of parametrised circles and edges forming an `n`-web
(`Skein.IsWebParam`).

See more: le-yu-quantum-traces-sl p.28
Convention: these are the page's stated n-webs, the generators of S: an n-web with a state ∂α → J; surfaces are the source's case, other dimensions a default outside it; distinct half-edge directions seen from the framing's tip give the cyclic order; heights in ℝ; framing up to >0 and tangent. -/
@[ext]
structure FramedWeb (n : ℕ) where
  /-- The oriented framed points. -/
  frames : Set (TangentPair (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
  /-- The vertices. -/
  vertices : Set (S × ℝ)
  /-- The end points with each state. -/
  states : Fin n → Set (S × ℝ)
  /-- The data are those of parametrised circles and edges that form an `n`-web. -/
  exists_param : ∃ (nC nE : ℕ) (c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) (s : Fin nE → Bool → Fin n),
    IsWebParam n c e ∧ frames = webFrames c e ∧ vertices = webVertices e ∧
      states = webStates e s

namespace FramedWeb

variable {I S} {n : ℕ}

/-- The empty web. -/
instance : EmptyCollection (FramedWeb I S n) where
  emptyCollection :=
    { frames := ∅
      vertices := ∅
      states := fun _ => ∅
      exists_param := by
        refine ⟨0, 0, Fin.elim0, Fin.elim0, Fin.elim0, ?_, ?_, ?_, ?_⟩
        · exact ⟨fun i => i.elim0, fun j => j.elim0, fun i => i.elim0, fun i => i.elim0,
            fun j => j.elim0, fun x => x.1.elim0, fun x => x.1.elim0, fun x => x.1.elim0⟩
        · exact (eq_empty_iff_forall_notMem.2 fun x hx => by
            rcases hx with hx | hx <;> obtain ⟨i, -⟩ := mem_iUnion.1 hx <;> exact i.elim0).symm
        · exact (eq_empty_iff_forall_notMem.2 fun p hp => by
            obtain ⟨-, x, -⟩ := hp; exact x.1.elim0).symm
        · exact funext fun k => (eq_empty_iff_forall_notMem.2 fun p hp => by
            obtain ⟨-, x, -⟩ := hp; exact x.1.elim0).symm }

/-- The points of a web. -/
def carrier (W : FramedWeb I S n) : Set (S × ℝ) :=
  Sigma.fst '' W.frames

/-- A web is closed when it has no end points on the walls; equivalently, it does not meet the walls
(`Skein.FramedWeb.isClosed_iff_disjoint`).

See more: le-yu-quantum-traces-sl p.28
Convention: webs are FramedWebs, whose rigid half-edges, of distinct directions seen along the framing, carry the cyclic orders; for n ≥ 2 these are the webs without endpoints, as inner ends are n-valent vertices and only ends on walls carry states; n ≤ 1 is a default outside the source. -/
def IsClosed (W : FramedWeb I S n) : Prop :=
  ∀ k, W.states k = ∅

/-- One isotopy step: `W` and `W'` are the two ends of a family of drawings of `n`-webs with
parameter `u` in `[0, 1]`, in which the numbers of circles and of edges and the states are fixed,
the curves depend smoothly on `u` and the time jointly, and the framings continuously. -/
def Deformation (W W' : FramedWeb I S n) : Prop :=
  ∃ (nC nE : ℕ) (c : ℝ → Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (e : ℝ → Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (s : Fin nE → Bool → Fin n),
    (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (fun p : ℝ × ℝ => (c p.1 i p.2).proj) ∧
      Continuous fun p : ℝ × ℝ => c p.1 i p.2) ∧
    (∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (fun p : ℝ × ℝ => (e p.1 j p.2).proj)
        (univ ×ˢ Icc 0 1) ∧
      ContinuousOn (fun p : ℝ × ℝ => e p.1 j p.2) (univ ×ˢ Icc 0 1)) ∧
    (∀ u ∈ Icc (0 : ℝ) 1, IsWebParam n (c u) (e u)) ∧
    W.frames = webFrames (c 0) (e 0) ∧ W.vertices = webVertices (e 0) ∧
    W.states = webStates (e 0) s ∧
    W'.frames = webFrames (c 1) (e 1) ∧ W'.vertices = webVertices (e 1) ∧
    W'.states = webStates (e 1) s

/-- Two stated `n`-webs are **isotopic** if one can be deformed into the other through stated
`n`-webs: they are joined by a chain of families of webs that depend smoothly on a parameter.  On
the webs of the source, with cyclic orders as data, this is isotopy through webs whose half-edges
leave counterclockwise, by `Skein.OrderedWeb.isotopic_toFramedWeb_iff`; for `n ≥ 2` it preserves the
height order and the states of the end points, by `Skein.FramedWeb.Isotopic.exists_equiv_ends`.  In
such a family end points stay on their walls with distinct heights, so an isotopy preserves the
height order, and it preserves the states and the cyclic order at every vertex.  On an oriented
surface the isotopy classes are those of the webs of the source, with cyclic orders as data, whose
half-edges leave counterclockwise (`Skein.OrderedWeb.exists_equiv_isotopyClasses`).  Half-edges at a
vertex do not pass over each other; why they may not is said at `Skein.FramedWeb`.

See more: le-yu-quantum-traces-sl p.28
Convention: curves move smoothly, framings continuously; isotopy is the equivalence they generate; half-edge directions at a vertex, seen along the framing, carry its cyclic order and never meet during an isotopy, so it is preserved; n ≥ 2 is the source's case, n ≤ 1 a default outside it. -/
def Isotopic : FramedWeb I S n → FramedWeb I S n → Prop :=
  Relation.EqvGen Deformation

end FramedWeb

end Skein
