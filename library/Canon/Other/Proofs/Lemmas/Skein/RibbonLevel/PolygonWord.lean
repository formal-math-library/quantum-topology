import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.Cluster
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.Polygon

/-!
# The word of a regular polygonal ribbon graph

The heights of the vertices and coupons are taken in increasing order and a level is put half way
between neighbours. Between two such levels the word is that of the path of levels up to the
event, the legs stopping a little before it, that of the cluster at the event, and that of the
path up to the next level.

## Main definitions

* `Canon.Skein.RibbonLevel.Layout.slabWord`: the word of one event between two levels.
* `Canon.Skein.RibbonLevel.Layout.word`: the word of a layout.
-/

noncomputable section

open Set

namespace Canon.Skein.RibbonLevel

open SlicedTangle

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {S : Shape κ Coupon}

/-- The horizontal coordinates of a point of space. -/
def planeCoords (p : Point) : ℝ × ℝ := (p 0, p 2)

/-- The horizontal vector that differs from `f` by a multiple of `d`. -/
def horizontalPart (d f : Point) : ℝ × ℝ := planeCoords f - (f 1 / d 1) • planeCoords d

namespace Shape

/-- The vertices and coupons. -/
abbrev EventNode (S : Shape κ Coupon) : Type := Fin S.numVertices ⊕ Fin S.numCoupons

/-- A vertex or a coupon as a node. -/
def eventNode : S.EventNode → S.Node := Sum.elim .inl fun c => .inr (.inl c)

/-- The segment at a stop. -/
def segmentAtStop (a : Stop S.label S.numBottom S.numTop) : Fin S.numSegments :=
  if h : stopArrives S.bottom S.top a = true then S.head.symm (.inr ⟨a, h⟩)
  else S.tail.symm (.inr ⟨a, by simpa using h⟩)

variable (S) in
/-- An event of a shape: what happens, and the segments of its legs below and above. -/
structure NodeEvent where
  /-- What happens. -/
  event : Event κ Coupon
  /-- The segments below. -/
  below : Fin event.src.length → Fin S.numSegments
  /-- The segments above. -/
  above : Fin event.tgt.length → Fin S.numSegments

end Shape

namespace Layout

variable (L : Layout S)

/-- The parameter at which a segment reaches a height. -/
def paramAt (k : Fin S.numSegments) (h : ℝ) : ℝ := (h - L.pos (S.node k false) 1) / L.dir k 1

/-- The place of a segment at one height with the horizontal framing at another one. -/
def levelPoint (k : Fin S.numSegments) (h h' : ℝ) : (ℝ × ℝ) × (ℝ × ℝ) :=
  (planeCoords (L.point k (L.paramAt k h)),
    horizontalPart (L.dir k) (L.frameAt k (L.paramAt k h')))

/-- The segments that pass through a height. -/
abbrev Crossing (h : ℝ) : Type :=
  {k : Fin S.numSegments //
    (L.pos (S.node k false) 1 - h) * (L.pos (S.node k true) 1 - h) < 0}

instance (h : ℝ) : Fintype (L.Crossing h) := Fintype.ofFinite _

/-- The colour of a segment, directed upwards when it rises. -/
def segmentEnd (k : Fin S.numSegments) : TangleEnd κ := (S.colour k, decide (0 < L.dir k 1))

/-- The ends of the segments through a height. -/
def crossingEnd (h : ℝ) (k : L.Crossing h) : TangleEnd κ := L.segmentEnd k.1

/-- The level at a height. -/
def levelAt (h : ℝ) : Level (L.Crossing h) := fun k => L.levelPoint k.1 h h

/-- What happens at a vertex or a coupon, the arriving segment being the first leg. -/
def eventAt : S.EventNode → S.NodeEvent
  | .inl v =>
    let k₀ := S.segmentAt v true
    let k₁ := S.segmentAt v false
    if 0 < L.dir k₀ 1 then
      if 0 < L.dir k₁ 1 then ⟨.pass (S.colour k₀, true), fun _ => k₀, fun _ => k₁⟩
      else ⟨.maximum (S.colour k₀, true), fun j => if j.1 = 0 then k₀ else k₁, fun j => j.elim0⟩
    else
      if 0 < L.dir k₁ 1 then
        ⟨.minimum (S.colour k₀, false), fun j => j.elim0, fun j => if j.1 = 0 then k₀ else k₁⟩
      else ⟨.pass (S.colour k₀, false), fun _ => k₁, fun _ => k₀⟩
  | .inr c =>
    ⟨.coupon (S.label c), fun j => S.segmentAtStop (.inl ⟨c, .inl j⟩),
      fun j => S.segmentAtStop (.inl ⟨c, .inr j⟩)⟩

/-- The cluster of an event, its legs cut a distance `δ` from it in height. -/
def clusterAt (a : S.EventNode) (E : S.NodeEvent) (δ : ℝ) :
    Cluster E.event (L.Crossing (L.height a)) :=
  (L.levelAt (L.height a), planeCoords (L.pos (Shape.eventNode a)),
    fun j => ((L.levelPoint (E.below j) (L.height a - δ) (L.height a)).1 -
        planeCoords (L.pos (Shape.eventNode a)),
      (L.levelPoint (E.below j) (L.height a - δ) (L.height a)).2),
    fun j => ((L.levelPoint (E.above j) (L.height a + δ) (L.height a)).1 -
        planeCoords (L.pos (Shape.eventNode a)),
      (L.levelPoint (E.above j) (L.height a + δ) (L.height a)).2))

/-- The path of levels up to an event, its legs stopping the height `δ` below it. -/
def belowPath (a : S.EventNode) (E : S.NodeEvent) (δ s : ℝ) :
    Level (L.Crossing (L.height a) ⊕ Fin E.event.src.length) :=
  Sum.elim (fun k => L.levelPoint k.1 s s)
    fun j => L.levelPoint (E.below j) (min s (L.height a - δ)) s

/-- The path of levels from an event on, its legs starting the height `δ` above it. -/
def abovePath (a : S.EventNode) (E : S.NodeEvent) (δ s : ℝ) :
    Level (L.Crossing (L.height a) ⊕ Fin E.event.tgt.length) :=
  Sum.elim (fun k => L.levelPoint k.1 s s)
    fun j => L.levelPoint (E.above j) (max s (L.height a + δ)) s

/-- The distance `δ` cuts the legs inside the slab and near the event. -/
structure IsCutSize (a : S.EventNode) (E : S.NodeEvent) (p q δ : ℝ) : Prop where
  pos : 0 < δ
  lt_below : δ < L.height a - p
  lt_above : δ < q - L.height a
  isValid : (L.clusterAt a E δ).IsValid
  isLevel_below : ∀ s ∈ Icc p (L.height a), IsLevel (L.belowPath a E δ s)
  isLevel_above : ∀ s ∈ Icc (L.height a) q, IsLevel (L.abovePath a E δ s)

/-- The distance `δ`, like every smaller one, cuts the legs inside the slab, near the event. -/
def IsSlabSize (a : S.EventNode) (E : S.NodeEvent) (p q δ : ℝ) : Prop :=
  0 < δ ∧ ∀ δ' ∈ Ioc 0 δ, L.IsCutSize a E p q δ'

/-- The word of a slab for a given cut of the legs. -/
def cutWord (a : S.EventNode) (E : S.NodeEvent) (p q δ : ℝ) : List (Slice κ Coupon) :=
  levelWord (Cluster.belowEnd (L.crossingEnd (L.height a)) E.event) (L.belowPath a E δ) p
      (L.height a) ++ (L.clusterAt a E δ).word (L.crossingEnd (L.height a)) ++
    levelWord (Cluster.aboveEnd (L.crossingEnd (L.height a)) E.event) (L.abovePath a E δ)
      (L.height a) q

/-- The word between two levels with one event between them. -/
def slabWord (p q : ℝ) (a : S.EventNode) : List (Slice κ Coupon) :=
  L.cutWord a (L.eventAt a) p q (Classical.epsilon (L.IsSlabSize a (L.eventAt a) p q))

/-- The word from a level up to the top, the events between being given in their order. -/
def wordFrom : ℝ → List S.EventNode → List (Slice κ Coupon)
  | p, [] => levelWord (L.crossingEnd ((p + 1) / 2)) (fun s k => L.levelPoint k.1 s s) p 1
  | p, a :: l =>
    L.slabWord p ((L.height a + (l.head?.map L.height).getD 1) / 2) a ++
      wordFrom ((L.height a + (l.head?.map L.height).getD 1) / 2) l

/-- The vertices and coupons from the lowest to the highest. -/
def eventOrder : List S.EventNode :=
  Finset.univ.toList.mergeSort fun a b => decide (L.height a ≤ L.height b)

/-- The word of a layout, from the ends at the bottom to those at the top. -/
def word : List (Slice κ Coupon) := L.wordFrom (-1) L.eventOrder

end Layout

end Canon.Skein.RibbonLevel

end
