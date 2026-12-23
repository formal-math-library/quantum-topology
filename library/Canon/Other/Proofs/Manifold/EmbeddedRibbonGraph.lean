import Canon.Other.Proofs.Knot.Link.Basic
import Canon.Other.Proofs.Knot.Tangle.IntervalReparam
import Canon.Other.Proofs.Knot.Tangle.Sliced
import Canon.Other.Proofs.Manifold.Orientation
import Canon.Other.Proofs.Manifold.StandardOrientation
import Canon.Other.Proofs.Skein.FramedLink
import Mathlib.Analysis.Complex.Circle

/-!
# Ribbon graphs in manifolds

A ribbon graph in a manifold is given by its cores: finitely many framed circles and framed arcs,
and squares as coupons. Every end of an arc is attached to a place on the bottom or on the top side
of a coupon, or is free. Where the free ends lie is left to the users: in a decorated cobordism
they are on the boundary, in a diagram of a surface on the two faces. Strands carry colours and
coupons are taken from any family, as for sliced diagrams; for colours in a category with duals the
family is `Canon.CouponColour`.

## Main definitions

* `Canon.EmbeddedRibbonGraph`: coloured ribbon graphs in a manifold, closed when no end is free.
* `Canon.IsMeridianLoop`: positively oriented meridians of an oriented curve in a 3-manifold.
* `Canon.EmbeddedRibbonGraph.IsCarriedBy`: a map carries one ribbon graph to another.
-/

noncomputable section

open Set Module
open scoped Manifold ContDiff

namespace Canon

universe u v w

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

variable (κ Coupon) in
/-- What a coupon carries: the ends on its bottom and top sides, in their order, and its colour,
an element of the family at those two sides. -/
abbrev CouponLabel : Type (max u v) :=
  Σ (bottom : List (TangleEnd κ)) (top : List (TangleEnd κ)), Coupon bottom top

namespace CouponLabel

/-- The ends on the bottom side, from left to right. -/
abbrev bottom (a : CouponLabel κ Coupon) : List (TangleEnd κ) := a.1

/-- The ends on the top side, from left to right. -/
abbrev top (a : CouponLabel κ Coupon) : List (TangleEnd κ) := a.2.1

/-- The colour. -/
abbrev box (a : CouponLabel κ Coupon) : Coupon a.bottom a.top := a.2.2

/-- A label with the given sides and colour. -/
@[match_pattern]
abbrev mk (bottom top : List (TangleEnd κ)) (box : Coupon bottom top) : CouponLabel κ Coupon :=
  ⟨bottom, top, box⟩

@[simp]
theorem bottom_mk (s t : List (TangleEnd κ)) (f : Coupon s t) :
    CouponLabel.bottom (⟨s, t, f⟩ : CouponLabel κ Coupon) = s := rfl

@[simp]
theorem top_mk (s t : List (TangleEnd κ)) (f : Coupon s t) :
    CouponLabel.top (⟨s, t, f⟩ : CouponLabel κ Coupon) = t := rfl

@[simp]
theorem box_mk (s t : List (TangleEnd κ)) (f : Coupon s t) :
    CouponLabel.box (⟨s, t, f⟩ : CouponLabel κ Coupon) = f := rfl

@[ext]
theorem ext {a b : CouponLabel κ Coupon} (h₁ : a.bottom = b.bottom) (h₂ : a.top = b.top)
    (h₃ : HEq a.box b.box) : a = b := by
  obtain ⟨s, t, f⟩ := a
  obtain ⟨s', t', f'⟩ := b
  cases h₁
  cases h₂
  cases h₃
  rfl

variable (a : CouponLabel κ Coupon)

/-- The places for the ends of strands on the two horizontal sides of a coupon. -/
abbrev Port : Type := Fin a.bottom.length ⊕ Fin a.top.length

/-- The colour and the direction of the strand at a place. -/
def portEnd : a.Port → TangleEnd κ := Sum.elim a.bottom.get a.top.get

/-- Where a place lies on the unit square: on each side the places divide it into equal parts. -/
def portPoint : a.Port → ℝ × ℝ :=
  Sum.elim (fun j => (((j : ℕ) + 1 : ℝ) / (a.bottom.length + 1), 0))
    (fun j => (((j : ℕ) + 1 : ℝ) / (a.top.length + 1), 1))

/-- The strand at a place runs into the coupon: upwards at the bottom, downwards at the top. -/
def arrives : a.Port → Bool :=
  Sum.elim (fun j => (a.bottom.get j).2) (fun j => !(a.top.get j).2)

end CouponLabel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type w) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable (κ Coupon) in
/-- A ribbon graph in a manifold, with strands coloured in `κ` and coupons from the given family:
framed circles and framed arcs and embedded squares, disjoint apart from the ends of arcs. An end
is free or lies at a place of a coupon, where the arc has the colour and direction of the place,
is perpendicular to the side and has its framing along the side, turned anticlockwise from it.

-/
structure EmbeddedRibbonGraph where
  /-- The number of closed strands. -/
  numLoops : ℕ
  /-- The number of arcs. -/
  numEdges : ℕ
  /-- The number of coupons. -/
  numCoupons : ℕ
  /-- The number of free ends. -/
  numEnds : ℕ
  /-- The closed strands, as points with framing vectors, of period one. -/
  loop : Fin numLoops → ℝ → TangentBundle I M
  /-- The arcs, as points with framing vectors, parametrised by `[0, 1]`. -/
  edge : Fin numEdges → ℝ → TangentBundle I M
  /-- The squares of the coupons. -/
  coupon : Fin numCoupons → ℝ × ℝ → M
  /-- The colours of the closed strands. -/
  loopColour : Fin numLoops → κ
  /-- The colours of the arcs. -/
  edgeColour : Fin numEdges → κ
  /-- What the coupons carry. -/
  label : Fin numCoupons → CouponLabel κ Coupon
  /-- Where the ends of arcs are; `0` is the initial end. -/
  endpoint : Fin numEdges × Fin 2 ≃ (Σ c, (label c).Port) ⊕ Fin numEnds
  isFramedLinkBand : IsFramedLinkBand loop
  smooth_edge : ∀ i, ContMDiffOn 𝓘(ℝ) I.tangent ∞ (edge i) (Icc 0 1)
  independent_edge : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ
    ![(mfderivWithin 𝓘(ℝ) I (fun u => (edge i u).proj) (Icc 0 1) t (1 : ℝ) : E), (edge i t).2]
  smooth_coupon : ∀ c, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (coupon c)
  immersed_coupon : ∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1,
    Function.Injective (differential 𝓘(ℝ, ℝ × ℝ) I (coupon c) p)
  injOn_edge : InjOn (fun p : Fin numEdges × ℝ => (edge p.1 p.2).proj) {p | p.2 ∈ Icc (0 : ℝ) 1}
  injOn_coupon : InjOn (fun p : Fin numCoupons × (ℝ × ℝ) => coupon p.1 p.2)
    {p | p.2 ∈ Icc (0 : ℝ × ℝ) 1}
  loop_ne_edge : ∀ i j s, ∀ t ∈ Icc (0 : ℝ) 1, (loop i s).proj ≠ (edge j t).proj
  loop_notMem_coupon : ∀ i s c, (loop i s).proj ∉ coupon c '' Icc (0 : ℝ × ℝ) 1
  edge_notMem_coupon : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ c,
    (edge i t).proj ∉ coupon c '' Icc (0 : ℝ × ℝ) 1
  end_notMem_coupon : ∀ i b e, endpoint (i, b) = Sum.inr e → ∀ c,
    (edge i ((b : ℕ) : ℝ)).proj ∉ coupon c '' Icc (0 : ℝ × ℝ) 1
  attached : ∀ i b c (p : (label c).Port), endpoint (i, b) = Sum.inl ⟨c, p⟩ →
    edgeColour i = ((label c).portEnd p).1 ∧ decide (b = 1) = (label c).arrives p ∧
      (edge i ((b : ℕ) : ℝ)).proj = coupon c ((label c).portPoint p) ∧
      ∃ a e : ℝ, 0 < (if ((label c).portEnd p).2 then a else -a) ∧ a * e < 0 ∧
        (mfderivWithin 𝓘(ℝ) I (fun u => (edge i u).proj) (Icc 0 1) ((b : ℕ) : ℝ) (1 : ℝ) : E) =
          a • differential 𝓘(ℝ, ℝ × ℝ) I (coupon c) ((label c).portPoint p) (0, 1) ∧
        ((edge i ((b : ℕ) : ℝ)).2 : E) =
          e • differential 𝓘(ℝ, ℝ × ℝ) I (coupon c) ((label c).portPoint p) (1, 0)

variable {I M}

namespace EmbeddedRibbonGraph

variable (T : EmbeddedRibbonGraph κ Coupon I M)

/-- The strands of a ribbon graph: its closed strands, then its arcs. -/
abbrev Strand : Type := Fin T.numLoops ⊕ Fin T.numEdges

/-- A strand as points with framing vectors. -/
def band : T.Strand → ℝ → TangentBundle I M := Sum.elim T.loop T.edge

/-- The core of a strand. -/
def curve (e : T.Strand) (t : ℝ) : M := (T.band e t).proj

/-- The colour of a strand. -/
def strandColour : T.Strand → κ := Sum.elim T.loopColour T.edgeColour

/-- The parameters of a strand: the line for a closed one and `[0, 1]` for an arc. -/
def domain : T.Strand → Set ℝ := Sum.elim (fun _ => univ) (fun _ => Icc 0 1)

/-- The velocity of a strand. -/
def velocity (e : T.Strand) (t : ℝ) : E :=
  mfderivWithin 𝓘(ℝ) I (T.curve e) (T.domain e) t (1 : ℝ)

/-- The subset of the manifold covered by a ribbon graph. -/
def image : Set M :=
  (⋃ e, T.curve e '' T.domain e) ∪ ⋃ c, T.coupon c '' Icc (0 : ℝ × ℝ) 1

end EmbeddedRibbonGraph

section Meridian

/-- A meridian of the piece `a` of the set `K`, oriented by the parameter in `D`, in an oriented
3-manifold, with or without boundary: in a positively oriented open copy of space that meets `K` in the vertical axis, run
upwards by `a`, it is the unit circle of the horizontal plane, run anticlockwise. It bounds the
unit disc, which meets the curve once and with sign `+1`.

-/
def IsMeridianLoop (o : ManifoldOrientation I M) (K : Set M) (a : ℝ → M) (D : Set ℝ)
    (γ : C(Circle, ↥Kᶜ)) : Prop :=
  ∃ φ : EuclideanSpace ℝ (Fin 3) → M, (∀ x, IsLocalDiffeomorphAt (𝓡 3) I ∞ φ x) ∧
    Function.Injective φ ∧ IsOrientationPreserving (standardOrientation 3) o φ ∧
    (∀ x, φ x ∈ K ↔ x 0 = 0 ∧ x 1 = 0) ∧
    (∃ s : ℝ → ℝ, StrictMono s ∧ Continuous s ∧ ∀ z, s z ∈ D ∧ φ !₂[0, 0, z] = a (s z)) ∧
    ∀ w : Circle, (γ w : M) = φ !₂[(w : ℂ).re, (w : ℂ).im, 0]

end Meridian

section Carried

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

namespace EmbeddedRibbonGraph

/-- `f` takes the strand `e` to the strand `e'` with parameter `h`, and the deformation `F`
through nowhere tangent fields joins the pushed framing to the framing of `e'`, the fields at
the parameters in `fixed` changing only by positive factors. -/
def CarriesStrand (f : M → N) (T : EmbeddedRibbonGraph κ Coupon I M)
    (T' : EmbeddedRibbonGraph κ Coupon J N) (e : T.Strand) (e' : T'.Strand) (h : ℝ → ℝ)
    (fixed : Set ℝ) (F : ℝ × ℝ → TangentBundle J N) : Prop :=
  (∀ t ∈ T.domain e, f (T.curve e t) = T'.curve e' (h t)) ∧
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) J.tangent ∞ F (Icc 0 1 ×ˢ T.domain e) ∧
    (∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ T.domain e, (F (u, t)).proj = T'.curve e' (h t) ∧
      LinearIndependent ℝ ![T'.velocity e' (h t), ((F (u, t)).2 : E')]) ∧
    (∀ t ∈ T.domain e, ((F (0, t)).2 : E') = differential I J f (T.curve e t) (T.band e t).2 ∧
      (F (1, t)).2 = (T'.band e' (h t)).2) ∧
    ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ fixed,
      ∃ a : ℝ, 0 < a ∧ ((F (u, t)).2 : E') = a • ((F (0, t)).2 : E')

/-- The map `f` carries the ribbon graph `T` onto `T'`, as framed coloured graphs: it takes coupons
onto coupons with the same label, their corners and places kept and so each side, and cores onto cores of the same
colour and direction, and the pushed framing is the given one up to homotopy through fields nowhere
tangent to the core, relative to the ends.

-/
def IsCarriedBy (f : M → N) (T : EmbeddedRibbonGraph κ Coupon I M)
    (T' : EmbeddedRibbonGraph κ Coupon J N) : Prop :=
  ∃ (eL : Fin T.numLoops ≃ Fin T'.numLoops) (eE : Fin T.numEdges ≃ Fin T'.numEdges)
    (eC : Fin T.numCoupons ≃ Fin T'.numCoupons),
    (∀ i, T'.loopColour (eL i) = T.loopColour i) ∧
    (∀ i, T'.edgeColour (eE i) = T.edgeColour i) ∧
    (∀ c, T'.label (eC c) = T.label c) ∧
    (∀ c, ∃ ρ : ℝ × ℝ → ℝ × ℝ, ContDiff ℝ ∞ ρ ∧
      BijOn ρ (Icc (0 : ℝ × ℝ) 1) (Icc (0 : ℝ × ℝ) 1) ∧
      EqOn ρ id ({(0, 0), (1, 0), (0, 1), (1, 1)} ∪ range (T.label c).portPoint) ∧
      ∀ p ∈ Icc (0 : ℝ × ℝ) 1, f (T.coupon c p) = T'.coupon (eC c) (ρ p)) ∧
    (∀ i, ∃ (h : CircleReparam) (F : ℝ × ℝ → TangentBundle J N),
      CarriesStrand f T T' (Sum.inl i) (Sum.inl (eL i)) h.toFun ∅ F ∧
        ∀ u t, F (u, t + 1) = F (u, t)) ∧
    ∀ i, ∃ (h : IntervalReparam) (F : ℝ × ℝ → TangentBundle J N),
      CarriesStrand f T T' (Sum.inr i) (Sum.inr (eE i)) h.toFun {0, 1} F

end EmbeddedRibbonGraph

end Carried

end Canon

end
