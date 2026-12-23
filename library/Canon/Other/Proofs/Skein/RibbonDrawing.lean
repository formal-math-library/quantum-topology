import Canon.Other.Proofs.Manifold.EmbeddedRibbonGraph.Isotopy
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Pictures of ribbon graphs and drawings of sliced diagrams

A graph is determined, up to numbering and reparametrisation of its ribbons, by its picture: the
points that it covers, with framing, direction and colour. A picture in space is a drawing of a
sliced diagram when its projection to the plane of the first two coordinates is that diagram, the
second coordinate being the height: levels cut it into slabs, and in each slab two walls separate
one elementary tangle from the strands to its left and to its right. A viewer looks from the
positive third direction, and ribbons are framed parallel to the plane, to the left of their cores.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Skein

universe u v w

section Picture

variable (κ : Type u) (Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type w) [TopologicalSpace M] [ChartedSpace H M]

/-- A point of a ribbon with what it carries there: the framing vector, a vector pointing in the
direction of the ribbon and the colour. -/
abbrev RibbonPoint : Type _ := TangentBundle I M × TangentBundle I M × κ

/-- A picture: a set of decorated points of ribbons, and a set of coupons given as parametrised
squares with what they carry. -/
abbrev RibbonPicture : Type _ :=
  Set (RibbonPoint κ I M) × Set ((Icc (0 : ℝ × ℝ) 1 → M) × CouponLabel κ Coupon)

variable {κ Coupon I M}

namespace RibbonPoint

/-- The point with the framing vector. -/
abbrev framed (d : RibbonPoint κ I M) : TangentBundle I M := d.1

/-- The point with a vector in the direction of the ribbon. -/
abbrev direction (d : RibbonPoint κ I M) : TangentBundle I M := d.2.1

/-- The colour of the ribbon. -/
abbrev colour (d : RibbonPoint κ I M) : κ := d.2.2

end RibbonPoint

namespace RibbonPicture

/-- The decorated points of the ribbons of a picture. -/
abbrev ribbons (P : RibbonPicture κ Coupon I M) : Set (RibbonPoint κ I M) := P.1

/-- The coupons of a picture. -/
abbrev coupons (P : RibbonPicture κ Coupon I M) :
    Set ((Icc (0 : ℝ × ℝ) 1 → M) × CouponLabel κ Coupon) := P.2

/-- The points covered by the ribbons of a picture. -/
def ribbonSet (P : RibbonPicture κ Coupon I M) : Set M :=
  (fun d => d.framed.proj) '' P.ribbons

/-- The points covered by a picture. -/
def points (P : RibbonPicture κ Coupon I M) : Set M :=
  P.ribbonSet ∪ ⋃ c ∈ P.coupons, range c.1

/-- The part of a picture in a region: the ribbon points in it and the coupons that meet it. -/
def restrict (P : RibbonPicture κ Coupon I M) (U : Set M) : RibbonPicture κ Coupon I M :=
  ({d ∈ P.ribbons | d.framed.proj ∈ U}, {c ∈ P.coupons | ∃ p, c.1 p ∈ U})

/-- The two pictures taken together. -/
protected def union (P Q : RibbonPicture κ Coupon I M) : RibbonPicture κ Coupon I M :=
  (P.ribbons ∪ Q.ribbons, P.coupons ∪ Q.coupons)

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- The image of a picture under a map, vectors being moved by its differential. -/
def map (f : N → M) (P : RibbonPicture κ Coupon J N) : RibbonPicture κ Coupon I M :=
  ((fun d => (tangentMap J I f d.framed, tangentMap J I f d.direction, d.colour)) '' P.ribbons,
    (fun c => (f ∘ c.1, c.2)) '' P.coupons)

/-- The picture of a graph: every point of every strand with its framing vector, each positive
multiple of its velocity and its colour, and every coupon. -/
def ofGraph [IsManifold I ∞ M]
    (T : EmbeddedRibbonGraph κ Coupon I M) : RibbonPicture κ Coupon I M :=
  ({d | ∃ e, ∃ t ∈ T.domain e, ∃ r : ℝ, 0 < r ∧
      d = (T.band e t, ⟨T.curve e t, r • T.velocity e t⟩, T.strandColour e)},
    range fun c => (fun p : Icc (0 : ℝ × ℝ) 1 => T.coupon c p, T.label c))

variable [IsManifold I ∞ M]

/-- What a strand given by framed points, parameters and a colour puts into a picture: at each
parameter `t` the point with its framing vector, each positive multiple of the velocity of the core
at `t` (the image of the unit tangent vector of the line at `t` under the tangent map of the core)
and the colour. -/
def strandRibbon (b : ℝ → TangentBundle I M) (D : Set ℝ) (k : κ) : Set (RibbonPoint κ I M) :=
  {d | ∃ t ∈ D, ∃ r : ℝ, 0 < r ∧ d = (b t, ⟨(b t).proj,
    r • ((tangentMapWithin 𝓘(ℝ) I (fun u => (b u).proj) D ⟨t, (1 : ℝ)⟩).2 : E)⟩, k)}

/-- The ribbons of the picture are those of finitely many smooth arcs with framing fields, each arc
of one colour and directed by its velocity, and at every point they cover there is one framing
vector. -/
def IsOfArcs (P : RibbonPicture κ Coupon I M) : Prop :=
  ∃ (n : ℕ) (b : Fin n → ℝ → TangentBundle I M) (x : Fin n → κ),
    (∀ i, ContMDiffOn 𝓘(ℝ) I.tangent ∞ (b i) (Icc 0 1)) ∧
    (∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      (b i s).proj = (b j t).proj → b i s = b j t) ∧
    P.ribbons = ⋃ i, strandRibbon (b i) (Icc 0 1) (x i)

end RibbonPicture

end Picture

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

variable (κ Coupon) in
/-- A picture in space. -/
abbrev SpacePicture : Type _ :=
  RibbonPicture κ Coupon (𝓡 3) (EuclideanSpace ℝ (Fin 3))

/-- A coordinate of a vector at a point of space. -/
def coord (i : Fin 3) (v : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))) : ℝ :=
  EuclideanSpace.proj i v.2

/-- At this point the framing is parallel to the plane of the drawing and points to the left of
the direction of the ribbon, seen from the positive third direction. -/
def IsFramedLeft (d : RibbonPoint κ (𝓡 3) (EuclideanSpace ℝ (Fin 3))) : Prop :=
  coord 2 d.framed = 0 ∧
    0 < coord 0 d.direction * coord 1 d.framed - coord 1 d.direction * coord 0 d.framed

/-- The strands `γ i`, each running monotonically between the heights `lo i` and `hi i`, are the
ribbons of the picture: they cover the same points, the framing is to the left in the plane, and
inside its range of heights the strand `i` has the colour and the direction of the end `e i`. -/
def IsStrands (P : SpacePicture κ Coupon) {n : ℕ} (e : Fin n → TangleEnd κ) (lo hi : Fin n → ℝ)
    (γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  (∀ i, ContinuousOn (γ i) (Icc (lo i) (hi i))) ∧
  (∀ i, ∀ y ∈ Icc (lo i) (hi i), γ i y 1 = y) ∧
  P.ribbonSet = ⋃ i, γ i '' Icc (lo i) (hi i) ∧
  ∀ d ∈ P.ribbons, IsFramedLeft d ∧
    ∀ i, ∀ y ∈ Ioo (lo i) (hi i), d.framed.proj = γ i y →
      d.colour = (e i).1 ∧
        bif (e i).2 then 0 < coord 1 d.direction else coord 1 d.direction < 0

/-- A picture of vertical strands with the ends `s`, ordered from left to right at every height. -/
def IsVertical (P : SpacePicture κ Coupon) (s : List (TangleEnd κ)) (a b : ℝ) : Prop :=
  P.coupons = ∅ ∧ ∃ γ : Fin s.length → ℝ → EuclideanSpace ℝ (Fin 3),
    IsStrands P s.get (fun _ => a) (fun _ => b) γ ∧
      ∀ i j, i < j → ∀ y ∈ Icc a b, γ i y 0 < γ j y 0

/-- The unit square moved to the lower left corner `c`, with width `r` and height `h`, parallel to
the plane of the drawing. -/
def flatCoupon (c : EuclideanSpace ℝ (Fin 3)) (r h : ℝ) (p : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  c + (r * p.1) • EuclideanSpace.single 0 1 + (h * p.2) • EuclideanSpace.single 1 1

/-- A picture of one elementary tangle between the heights `a` and `b`: two strands that change
places once, the one from the lower left being nearer to the viewer exactly if the flag says so;
two strands issuing from a lowest, or meeting in a highest, point; or a flat coupon with strands
running to its places, in their order. -/
def IsElementary (P : SpacePicture κ Coupon) (a b : ℝ) :
    SlicedTangle.Generator κ Coupon → Prop
  | .crossing x y o => P.coupons = ∅ ∧
      ∃ (γ : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3)) (m : ℝ), m ∈ Ioo a b ∧
        IsStrands P ![x, y] (fun _ => a) (fun _ => b) γ ∧
        (∀ t ∈ Ico a m, γ 0 t 0 < γ 1 t 0) ∧ (∀ t ∈ Ioc m b, γ 1 t 0 < γ 0 t 0) ∧
        γ 0 m 0 = γ 1 m 0 ∧ bif o then γ 1 m 2 < γ 0 m 2 else γ 0 m 2 < γ 1 m 2
  | .cup x => P.coupons = ∅ ∧
      ∃ (γ : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3)) (m : ℝ), m ∈ Ioo a b ∧
        IsStrands P ![x, x.flip] (fun _ => m) (fun _ => b) γ ∧
        γ 0 m = γ 1 m ∧ ∀ t ∈ Ioc m b, γ 0 t 0 < γ 1 t 0
  | .cap x => P.coupons = ∅ ∧
      ∃ (γ : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3)) (m : ℝ), m ∈ Ioo a b ∧
        IsStrands P ![x, x.flip] (fun _ => a) (fun _ => m) γ ∧
        γ 0 m = γ 1 m ∧ ∀ t ∈ Ico a m, γ 0 t 0 < γ 1 t 0
  | @SlicedTangle.Generator.coupon _ _ s t box =>
      let l : CouponLabel κ Coupon := ⟨s, t, box⟩
      ∃ (c : EuclideanSpace ℝ (Fin 3)) (r h : ℝ)
        (γ : Fin (s.length + t.length) → ℝ → EuclideanSpace ℝ (Fin 3)),
        0 < r ∧ 0 < h ∧ a < c 1 ∧ c 1 + h < b ∧
        P.coupons = {(fun p : Icc (0 : ℝ × ℝ) 1 => flatCoupon c r h p, l)} ∧
        IsStrands P (Fin.append s.get t.get)
          (Fin.append (fun _ => a) fun _ => c 1 + h) (Fin.append (fun _ => c 1) fun _ => b) γ ∧
        (∀ i, γ (Fin.castAdd _ i) (c 1) = flatCoupon c r h (l.portPoint (.inl i))) ∧
        (∀ j, γ (Fin.natAdd _ j) (c 1 + h) = flatCoupon c r h (l.portPoint (.inr j))) ∧
        (∀ i i', i < i' → ∀ y ∈ Icc a (c 1),
          γ (Fin.castAdd _ i) y 0 < γ (Fin.castAdd _ i') y 0) ∧
        ∀ j j', j < j' → ∀ y ∈ Icc (c 1 + h) b,
          γ (Fin.natAdd _ j) y 0 < γ (Fin.natAdd _ j') y 0

/-- A picture of one slice between the heights `a` and `b`: two walls that it avoids separate its
elementary tangle from vertical strands on the left and on the right. -/
def IsSlice (P : SpacePicture κ Coupon) (x : SlicedTangle.Slice κ Coupon) (a b : ℝ) : Prop :=
  ∃ p q : ℝ → ℝ, ContinuousOn p (Icc a b) ∧ ContinuousOn q (Icc a b) ∧
    (∀ y ∈ Icc a b, p y < q y) ∧
    (∀ z ∈ P.points, z 1 ∈ Icc a b → z 0 ≠ p (z 1) ∧ z 0 ≠ q (z 1)) ∧
    IsVertical (P.restrict {z | z 1 ∈ Icc a b ∧ z 0 < p (z 1)}) x.left a b ∧
    IsElementary (P.restrict {z | z 1 ∈ Icc a b ∧ p (z 1) < z 0 ∧ z 0 < q (z 1)}) a b x.gen ∧
    IsVertical (P.restrict {z | z 1 ∈ Icc a b ∧ q (z 1) < z 0}) x.right a b

/-- A picture shows the word of slices between the heights `a` and `b`, in slabs stacked upwards;
above the last slice, or throughout if there is none, the strands with the ends `s` are vertical. -/
def IsWordPicture (P : SpacePicture κ Coupon) :
    List (SlicedTangle.Slice κ Coupon) → List (TangleEnd κ) → ℝ → ℝ → Prop
  | [], s, a, b => IsVertical (P.restrict {z | z 1 ∈ Icc a b}) s a b
  | x :: w, _, a, b => ∃ c ∈ Ioo a b, IsSlice P x a c ∧ IsWordPicture P w x.tgt c b

/-- The picture is a drawing of the sliced diagram `d` in the cube `[-1,1]³`: it stays away from
the four sides, its ribbons are smooth framed arcs directed along their velocities, and between the
heights `-1` and `1` its projection to the first two coordinates shows the slices of `d` from the
bottom to the top, with `d`'s crossings, colours, directions and coupons.


-/
def IsDrawing (P : SpacePicture κ Coupon) {s t : List (TangleEnd κ)}
    (d : SlicedTangle κ Coupon s t) : Prop :=
  (∀ z ∈ P.points, |z 0| < 1 ∧ |z 1| ≤ 1 ∧ |z 2| < 1) ∧ IsWordPicture P d.slices s (-1) 1 ∧
    P.IsOfArcs

end Canon.Skein
