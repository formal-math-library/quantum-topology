/-
Closed diagrams of ribbon graphs that draw the simplest knots and links.
-/
import Canon.RibbonDiagram.Basic

/-!
# Diagrams of the simplest links as ribbon graphs

Closed diagrams of ribbon graphs in an arbitrary monoidal category with duals: unknots with
framings `0`, `1` and `-1`, the two Hopf links, the two trefoils, split pairs of circles, and a
circle with a coupon.  They are built from diagrams with two strands directed upwards, whose
second strand is closed by an arc on its right and whose first strand is closed in the same way
by `RibbonDiagramB.closure`.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace RibbonDiagramB

namespace Links

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The row with the single end `(V, +)`. -/
abbrev pos (V : C) : FreeMonoidalCategory (C × Bool) := FreeMonoidalCategory.of (V, true)

/-- The row with the single end `(V, -)`. -/
abbrev neg (V : C) : FreeMonoidalCategory (C × Bool) := FreeMonoidalCategory.of (V, false)

/-- The cap that joins a strand `(V, +)` on the left to a strand `(V, -)` on the right: a full
twist of the first strand, the crossing of the two strands and the cap `cap V`. -/
def capRight (V : C) : RibbonDiagramB C ((pos V).tensor (neg V)) FreeMonoidalCategory.unit :=
  ((RibbonDiagramB.twist (pos V)).tensor (RibbonDiagramB.id (neg V))).comp
    ((RibbonDiagramB.crossing (pos V) (neg V)).comp (RibbonDiagramB.cap V))

/-- The cup that creates a strand `(V, -)` on the left and a strand `(V, +)` on the right: the
cup `cup V`, the crossing of its two strands and a full twist of the strand `(V, +)`. -/
def cupLeft (V : C) : RibbonDiagramB C FreeMonoidalCategory.unit ((neg V).tensor (pos V)) :=
  (RibbonDiagramB.cup V).comp
    ((RibbonDiagramB.crossing (pos V) (neg V)).comp
      ((RibbonDiagramB.id (neg V)).tensor (RibbonDiagramB.twist (pos V))))

/-- A diagram `B` with two strands directed upwards, coloured `V` and `W`, with its second
strand closed by an arc on the right of `B`. -/
def closeSecond {V W : C}
    (B : RibbonDiagramB C ((pos V).tensor (pos W)) ((pos V).tensor (pos W))) :
    RibbonDiagramB C (pos V) (pos V) :=
  (RibbonDiagramB.struct (ρ_ (pos V)).inv).comp
    ((((RibbonDiagramB.id (pos V)).tensor (RibbonDiagramB.cup W)).comp
        (RibbonDiagramB.struct (α_ (pos V) (pos W) (neg W)).inv)).comp
      (((B.tensor (RibbonDiagramB.id (neg W))).comp
          (RibbonDiagramB.struct (α_ (pos V) (pos W) (neg W)).hom)).comp
        (((RibbonDiagramB.id (pos V)).tensor (capRight W)).comp
          (RibbonDiagramB.struct (ρ_ (pos V)).hom))))

/-- A diagram `B` with a strand coloured `V` directed upwards and a strand coloured `W` directed
downwards, with its second strand closed by an arc on the right of `B`. -/
def closeSecondDown {V W : C}
    (B : RibbonDiagramB C ((pos V).tensor (neg W)) ((pos V).tensor (neg W))) :
    RibbonDiagramB C (pos V) (pos V) :=
  (RibbonDiagramB.struct (ρ_ (pos V)).inv).comp
    ((((RibbonDiagramB.id (pos V)).tensor (cupLeft W)).comp
        (RibbonDiagramB.struct (α_ (pos V) (neg W) (pos W)).inv)).comp
      (((B.tensor (RibbonDiagramB.id (pos W))).comp
          (RibbonDiagramB.struct (α_ (pos V) (neg W) (pos W)).hom)).comp
        (((RibbonDiagramB.id (pos V)).tensor (RibbonDiagramB.cap W)).comp
          (RibbonDiagramB.struct (ρ_ (pos V)).hom))))

/-- The unknot coloured `V` with the framing `0`: the closure of a single strand. -/
def unknot (V : C) : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit :=
  closure (RibbonDiagramB.id (pos V))

/-- The unknot coloured `V` with the framing `1`: the closure of a full twist. -/
def unknotTwist (V : C) : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit :=
  closure (RibbonDiagramB.twist (pos V))

/-- The unknot coloured `V` with the framing `-1`: the closure of the opposite full twist. -/
def unknotTwistInv (V : C) :
    RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit :=
  closure (RibbonDiagramB.twistInv (pos V))

/-- The Hopf link with linking number `1` and components coloured `V` and `W`, with the framings
`0`: the closure of the double crossing of two strands directed upwards. -/
def hopf (V W : C) : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit :=
  closure (closeSecond
    ((RibbonDiagramB.crossing (pos V) (pos W)).comp (RibbonDiagramB.crossing (pos W) (pos V))))

/-- The Hopf link with linking number `-1` and components coloured `V` and `W`: the closure of
the opposite double crossing of two strands directed upwards. -/
def hopfNeg (V W : C) : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit :=
  closure (closeSecond
    ((RibbonDiagramB.crossingInv (pos W) (pos V)).comp
      (RibbonDiagramB.crossingInv (pos V) (pos W))))

/-- The Hopf link of `hopf V W` with the direction of the component coloured `W` reversed, so
that the linking number is `-1`: the closure of the double crossing of a strand directed upwards
and a strand directed downwards. -/
def hopfDown (V W : C) : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit :=
  closure (closeSecondDown
    ((RibbonDiagramB.crossing (pos V) (neg W)).comp (RibbonDiagramB.crossing (neg W) (pos V))))

/-- The right-handed trefoil coloured `V`, with the framing `3`: the closure of three crossings
of two strands directed upwards. -/
def trefoilRight (V : C) : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit :=
  closure (closeSecond
    ((RibbonDiagramB.crossing (pos V) (pos V)).comp
      ((RibbonDiagramB.crossing (pos V) (pos V)).comp (RibbonDiagramB.crossing (pos V) (pos V)))))

/-- The left-handed trefoil coloured `V`, with the framing `-3`: the closure of three opposite
crossings of two strands directed upwards. -/
def trefoilLeft (V : C) : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit :=
  closure (closeSecond
    ((RibbonDiagramB.crossingInv (pos V) (pos V)).comp
      ((RibbonDiagramB.crossingInv (pos V) (pos V)).comp
        (RibbonDiagramB.crossingInv (pos V) (pos V)))))

/-- Two unlinked unknots coloured `V` and `W`, one drawn after the other. -/
def unlink (V W : C) : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit :=
  (unknot V).comp (unknot W)

/-- The unknot coloured `V` with the framing `0`, drawn with a full twist of the band of the two
strands `(V, +)` and `(V, -)` of a cup before they are joined: the two curls and the double
crossing of a full twist of a band of two strands, which cancel. -/
def unknotBand (V : C) : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit :=
  (RibbonDiagramB.cup V).comp
    ((RibbonDiagramB.twist ((pos V).tensor (neg V))).comp (capRight V))

/-- The unknot coloured `V` with the framing `-1`, drawn with one crossing: the two strands of a
cup cross once, the strand directed upwards passing over, and are joined by a cap. -/
def curlNeg (V : C) : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit :=
  (RibbonDiagramB.cup V).comp ((RibbonDiagramB.crossing (pos V) (neg V)).comp (RibbonDiagramB.cap V))

/-- The unknot coloured `V` with the framing `1`, drawn with one crossing: the two strands of a
cup cross once, the strand directed downwards passing over, and are joined by a cap. -/
def curlPos (V : C) : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit :=
  (RibbonDiagramB.cup V).comp
    ((RibbonDiagramB.crossingInv (neg V) (pos V)).comp (RibbonDiagramB.cap V))

/-- Two circles coloured `V` and `W`, each drawn as in `curlNeg`, side by side, with the diagram
`B` inserted between the crossings and the caps on the two middle strands: the strand `(V, +)`
of the first circle and the strand `(W, -)` of the second one. -/
def clasped {V W : C}
    (B : RibbonDiagramB C ((pos V).tensor (neg W)) ((pos V).tensor (neg W))) :
    RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit :=
  (RibbonDiagramB.struct (λ_ (𝟙_ (FreeMonoidalCategory (C × Bool)))).inv).comp
    ((((RibbonDiagramB.cup V).comp (RibbonDiagramB.crossing (pos V) (neg V))).tensor
        ((RibbonDiagramB.cup W).comp (RibbonDiagramB.crossing (pos W) (neg W)))).comp
      ((RibbonDiagramB.struct ((α_ (neg V) (pos V) ((neg W).tensor (pos W))).hom ≫
          (neg V) ◁ (α_ (pos V) (neg W) (pos W)).inv)).comp
        ((((RibbonDiagramB.id (neg V)).tensor (B.tensor (RibbonDiagramB.id (pos W)))).comp
            (RibbonDiagramB.struct ((neg V) ◁ (α_ (pos V) (neg W) (pos W)).hom ≫
              (α_ (neg V) (pos V) ((neg W).tensor (pos W))).inv))).comp
          (((RibbonDiagramB.cap V).tensor (RibbonDiagramB.cap W)).comp
            (RibbonDiagramB.struct (λ_ (𝟙_ (FreeMonoidalCategory (C × Bool)))).hom)))))

/-- The Hopf link with linking number `1` and components coloured `V` and `W`, each with the
framing `-1`, drawn with four crossings: in the clasp the strand directed downwards passes over
the strand directed upwards twice. -/
def hopfClasp (V W : C) : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit :=
  clasped ((RibbonDiagramB.crossingInv (neg W) (pos V)).comp
    (RibbonDiagramB.crossingInv (pos V) (neg W)))

/-- The Hopf link with linking number `-1` and components coloured `V` and `W`, each with the
framing `-1`, drawn with four crossings: in the clasp the strand directed upwards passes over
the strand directed downwards twice. -/
def hopfClaspNeg (V W : C) :
    RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit :=
  clasped ((RibbonDiagramB.crossing (pos V) (neg W)).comp (RibbonDiagramB.crossing (neg W) (pos V)))

/-- Two unlinked circles coloured `V` and `W`, each drawn as in `curlNeg`, side by side. -/
def unlinkClasp (V W : C) : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit :=
  clasped (RibbonDiagramB.id ((pos V).tensor (neg W)))

/-- Two unlinked circles coloured `V` and `W`: the band of the two strands of a cup coloured `V`
crosses over the band of the two strands of a cup coloured `W`, and then each band is closed by
a crossing of its two strands and a cap. -/
def slide (V W : C) : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit :=
  (RibbonDiagramB.struct (λ_ (𝟙_ (FreeMonoidalCategory (C × Bool)))).inv).comp
    (((RibbonDiagramB.cup V).tensor (RibbonDiagramB.cup W)).comp
      ((RibbonDiagramB.crossing ((pos V).tensor (neg V)) ((pos W).tensor (neg W))).comp
        ((((RibbonDiagramB.crossing (pos W) (neg W)).comp (RibbonDiagramB.cap W)).tensor
            ((RibbonDiagramB.crossing (pos V) (neg V)).comp (RibbonDiagramB.cap V))).comp
          (RibbonDiagramB.struct (λ_ (𝟙_ (FreeMonoidalCategory (C × Bool)))).hom))))

/-- A circle coloured `V` that carries a coupon coloured by the endomorphism `f` of `V`. -/
def couponLoop (V : C) (f : V ⟶ V) :
    RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit :=
  closure (RibbonDiagramB.coupon (pos V) (pos V) f)

end Links

end RibbonDiagramB
