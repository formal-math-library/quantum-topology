import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.Basic
import Canon.Other.Proofs.Manifold.EmbeddedRibbonGraph
import Mathlib.Analysis.Convex.Hull

/-!
# Polygonal ribbon graphs

A polygonal ribbon graph has straight segments between vertices, each vertex with a framing
vector that is interpolated along the segments, and coupons shrunk to points from which their
strands leave up and down in order. Its shape is the combinatorial part, a layout gives the
places and the framings; the height is the second coordinate.

## Main definitions

* `Canon.Skein.RibbonLevel.Shape`: vertices, coupons, ends and segments.
* `Canon.Skein.RibbonLevel.Layout.IsAdmissible`: the layouts that are ribbon graphs.
* `Canon.Skein.RibbonLevel.Layout.IsRegular`, `Canon.Skein.RibbonLevel.Layout.IsFine`: different
  heights, and short windows free of the rest.
-/

noncomputable section

open Set
open scoped RealInnerProductSpace

namespace Canon.Skein.RibbonLevel

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- Space, with the height as its second coordinate. -/
abbrev Point : Type := EuclideanSpace ℝ (Fin 3)

/-- The places where strands stop: those of the coupons and the ends at the bottom and the top. -/
abbrev Stop {k : ℕ} (label : Fin k → CouponLabel κ Coupon) (n m : ℕ) : Type :=
  (Σ c, (label c).Port) ⊕ (Fin n ⊕ Fin m)

/-- The colour and direction at a stop. -/
def stopEnd {k : ℕ} {label : Fin k → CouponLabel κ Coupon} {n m : ℕ} (b : Fin n → TangleEnd κ)
    (t : Fin m → TangleEnd κ) : Stop label n m → TangleEnd κ :=
  Sum.elim (fun p => (label p.1).portEnd p.2) (Sum.elim b t)

/-- A strand runs into the stop. -/
def stopArrives {k : ℕ} {label : Fin k → CouponLabel κ Coupon} {n m : ℕ} (b : Fin n → TangleEnd κ)
    (t : Fin m → TangleEnd κ) : Stop label n m → Bool :=
  Sum.elim (fun p => (label p.1).arrives p.2) (Sum.elim (fun i => !(b i).2) fun j => (t j).2)

variable (κ Coupon) in
/-- The combinatorial part of a polygonal ribbon graph: every vertex lies between two segments,
every place of a coupon and every end on one. -/
structure Shape where
  /-- The number of vertices other than stops. -/
  numVertices : ℕ
  /-- The number of coupons. -/
  numCoupons : ℕ
  /-- The number of ends at the bottom. -/
  numBottom : ℕ
  /-- The number of ends at the top. -/
  numTop : ℕ
  /-- The number of segments. -/
  numSegments : ℕ
  /-- What the coupons carry. -/
  label : Fin numCoupons → CouponLabel κ Coupon
  /-- The ends at the bottom. -/
  bottom : Fin numBottom → TangleEnd κ
  /-- The ends at the top. -/
  top : Fin numTop → TangleEnd κ
  /-- The colours of the segments. -/
  colour : Fin numSegments → κ
  /-- Where the segments begin. -/
  tail : Fin numSegments ≃
    Fin numVertices ⊕ {a : Stop label numBottom numTop // stopArrives bottom top a = false}
  /-- Where the segments finish. -/
  head : Fin numSegments ≃
    Fin numVertices ⊕ {a : Stop label numBottom numTop // stopArrives bottom top a = true}
  colour_vertex : ∀ v, colour (tail.symm (.inl v)) = colour (head.symm (.inl v))
  colour_tail : ∀ a, colour (tail.symm (.inr a)) = (stopEnd bottom top a.1).1
  colour_head : ∀ a, colour (head.symm (.inr a)) = (stopEnd bottom top a.1).1

namespace Shape

variable (S : Shape κ Coupon)

/-- The points of a polygonal graph: vertices, coupons and ends. -/
abbrev Node : Type := Fin S.numVertices ⊕ Fin S.numCoupons ⊕ (Fin S.numBottom ⊕ Fin S.numTop)

/-- The node of a stop. -/
def stopNode : Stop S.label S.numBottom S.numTop → S.Node :=
  Sum.elim (fun p => .inr (.inl p.1)) fun a => .inr (.inr a)

/-- The node at the beginning or at the end of a segment. -/
def node (k : Fin S.numSegments) : Bool → S.Node
  | false => Sum.elim .inl (fun a => S.stopNode a.1) (S.tail k)
  | true => Sum.elim .inl (fun a => S.stopNode a.1) (S.head k)

/-- The segment at a vertex, the arriving one for `true`. -/
def segmentAt (v : Fin S.numVertices) : Bool → Fin S.numSegments
  | false => S.tail.symm (.inl v)
  | true => S.head.symm (.inl v)

end Shape

/-- Where the nodes of a shape are, with their framings. -/
structure Layout (S : Shape κ Coupon) where
  /-- The vertices with their framing vectors. -/
  vertex : Fin S.numVertices → Point × Point
  /-- The points of the coupons. -/
  coupon : Fin S.numCoupons → Point
  /-- The level at the bottom. -/
  bottom : Level (Fin S.numBottom)
  /-- The level at the top. -/
  top : Level (Fin S.numTop)

namespace Layout

variable {S : Shape κ Coupon} (L : Layout S)

/-- The place of a node. -/
def pos : S.Node → Point
  | .inl v => (L.vertex v).1
  | .inr (.inl c) => L.coupon c
  | .inr (.inr (.inl i)) => !₂[(L.bottom i).1.1, -1, (L.bottom i).1.2]
  | .inr (.inr (.inr j)) => !₂[(L.top j).1.1, 1, (L.top j).1.2]

/-- The framing vector at a stop: at a coupon that of a flat coupon, to the left of its strand. -/
def stopFrame : Stop S.label S.numBottom S.numTop → Point
  | .inl p => !₂[if ((S.label p.1).portEnd p.2).2 then -1 else 1, 0, 0]
  | .inr (.inl i) => !₂[(L.bottom i).2.1, 0, (L.bottom i).2.2]
  | .inr (.inr j) => !₂[(L.top j).2.1, 0, (L.top j).2.2]

/-- The framing vector at the beginning or at the end of a segment. -/
def frame (k : Fin S.numSegments) : Bool → Point
  | false => Sum.elim (fun v => (L.vertex v).2) (fun a => L.stopFrame a.1) (S.tail k)
  | true => Sum.elim (fun v => (L.vertex v).2) (fun a => L.stopFrame a.1) (S.head k)

/-- The vector of a segment, from its beginning to its end. -/
def dir (k : Fin S.numSegments) : Point := L.pos (S.node k true) - L.pos (S.node k false)

/-- The point of a segment at a parameter in `[0, 1]`. -/
def point (k : Fin S.numSegments) (t : ℝ) : Point := L.pos (S.node k false) + t • L.dir k

/-- The framing vector at a parameter of a segment. -/
def frameAt (k : Fin S.numSegments) (t : ℝ) : Point :=
  (1 - t) • L.frame k false + t • L.frame k true

/-- The vector of the segment at a stop, pointing away from it. -/
def outward (a : Stop S.label S.numBottom S.numTop) : Point :=
  if h : stopArrives S.bottom S.top a = true then -L.dir (S.head.symm (.inr ⟨a, h⟩))
  else L.dir (S.tail.symm (.inr ⟨a, by simpa using h⟩))

/-- The layout is a polygonal ribbon graph: segments meet only at their nodes, framings are
nowhere tangent, also while a direction turns at a vertex, and strands leave the coupons and the
two faces strictly upwards or downwards, those of a coupon in their order. -/
structure IsAdmissible : Prop where
  independent : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ ![L.dir k, L.frameAt k t]
  independent_turn : ∀ v, ∀ α ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ
    ![(1 - α) • L.dir (S.segmentAt v true) + α • L.dir (S.segmentAt v false), (L.vertex v).2]
  embedded : ∀ k k' : Fin S.numSegments, ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
    L.point k t = L.point k' t' → (k = k' ∧ t = t') ∨
      ∃ b b' : Bool, t = (if b then 1 else 0) ∧ t' = (if b' then 1 else 0) ∧
        S.node k b = S.node k' b'
  pos_injective : Function.Injective L.pos
  ne_coupon : ∀ k c, ∀ t ∈ Ioo (0 : ℝ) 1, L.point k t ≠ L.coupon c
  isLevel_bottom : IsLevel L.bottom
  isLevel_top : IsLevel L.top
  vertex_mem : ∀ v, (L.vertex v).1 1 ∈ Ioo (-1 : ℝ) 1
  coupon_mem : ∀ c, L.coupon c 1 ∈ Ioo (-1 : ℝ) 1
  outward_bottom : ∀ c i, L.outward (.inl ⟨c, .inl i⟩) 1 < 0
  outward_top : ∀ c j, 0 < L.outward (.inl ⟨c, .inr j⟩) 1
  outward_start : ∀ i, 0 < L.outward (.inr (.inl i)) 1
  outward_finish : ∀ j, L.outward (.inr (.inr j)) 1 < 0
  order_bottom : ∀ c, StrictMono fun i : Fin (S.label c).bottom.length =>
    L.outward (.inl ⟨c, .inl i⟩) 0 / -L.outward (.inl ⟨c, .inl i⟩) 1
  order_top : ∀ c, StrictMono fun j : Fin (S.label c).top.length =>
    L.outward (.inl ⟨c, .inr j⟩) 0 / L.outward (.inl ⟨c, .inr j⟩) 1

/-- The heights of the vertices and coupons. -/
def height : Fin S.numVertices ⊕ Fin S.numCoupons → ℝ :=
  Sum.elim (fun v => (L.vertex v).1 1) fun c => L.coupon c 1

/-- No two vertices or coupons have one height. -/
def IsRegular : Prop := Function.Injective L.height

/-- The layouts have the same ends and their vertices and coupons are less than `η` apart. -/
def IsNear (L' : Layout S) (η : ℝ) : Prop :=
  L'.bottom = L.bottom ∧ L'.top = L.top ∧ (∀ v, dist (L'.vertex v) (L.vertex v) < η) ∧
    ∀ c, dist (L'.coupon c) (L.coupon c) < η

/-- The cosine of the angle between two vectors exceeds nine tenths. -/
def IsNarrow (x y : Point) : Prop := 9 / 10 * (‖x‖ * ‖y‖) < ⟪x, y⟫

/-- Each segment between two vertices and its two neighbours have almost one direction, and
nothing else of the graph meets their convex hull except at the two outer nodes. -/
def IsFine : Prop :=
  ∀ (k : Fin S.numSegments) (u v : Fin S.numVertices),
    S.node k false = .inl u → S.node k true = .inl v →
    let k₀ := S.segmentAt u true
    let k₂ := S.segmentAt v false
    IsNarrow (L.dir k₀) (L.dir k) ∧ IsNarrow (L.dir k) (L.dir k₂) ∧
      IsNarrow (L.dir k₀) (L.dir k₂) ∧
      ∀ k', k' ≠ k₀ → k' ≠ k → k' ≠ k₂ → ∀ t ∈ Icc (0 : ℝ) 1,
        L.point k' t ∈ convexHull ℝ ({L.pos (S.node k₀ false), (L.vertex u).1, (L.vertex v).1,
          L.pos (S.node k₂ true)} : Set Point) →
        L.point k' t = L.pos (S.node k₀ false) ∨ L.point k' t = L.pos (S.node k₂ true)

end Layout

end Canon.Skein.RibbonLevel

end
