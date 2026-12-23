/-
Tests for the link diagram drawn by a closed diagram of a ribbon graph.
-/
import Canon.RibbonDiagram.LinkCode
import Canon.RibbonDiagram.Witnesses.Links
import Canon.Lemmas.ModifiedTrace.ColoredUnit
import Canon.Lemmas.RibbonDiagram.Sweep.DrawnCode
import Canon.Diagram.Witnesses.Standard
import Canon.Diagram.Linking
import Canon.LinkPoly.ConwayPotential
import Canon.LinkPoly.Witnesses.Directed

/-!
# Tests for `RibbonDiagramB.linkCode`

General facts first: a closed diagram draws a link diagram exactly when it has no coupon (in the
picture of a diagram without coupons every arc has two ends, with opposite directions, and the
arcs cut out the number of faces that Euler's formula gives for a picture in the plane), and the
colour of a component of the drawn link diagram is the colour of the strand through each of its
darts (the strands that arrive at a row carry its signed colours, and arcs joined by caps have
the same colour).  These facts are proved in `Canon/Lemmas/RibbonDiagram`, where the picture is
swept from the bottom to the top.  A crossing whose two strands come back to it at the opposite
ends is not a picture in the plane, although its arcs join its ends in pairs: the formula is
not a consequence of the pairing.  Then the closed diagrams of
`Canon.RibbonDiagram.Witnesses.Links` are drawn in the category `ModifiedTrace.ColoredUnit ℤ`,
whose two objects serve as two colours, and the resulting link diagrams are compared with the
links they should be: number of components, number of faces, writhe and framings, linking
numbers, the colours of the components, and the Conway potential function.
-/

namespace RibbonDiagramB

namespace LinkCodeSanity

open CategoryTheory ModifiedTrace Links

universe v u

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The colour that `linkCode` gives to a component does not depend on the dart at which it is
read: when `linkCode L` is the link diagram of the finished picture `s` with the colours `c`,
the colour `c` of the component of a dart `d` is the colour of the strand through `d`, for
every dart `d` of the diagram. -/
theorem linkCode_colour_componentOf
    (L : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit)
    (s : LinkState C) (hs : s = (draw L [] (0, [], fun x => x, [], true)).2)
    (h₁ : ∀ d, s.edge (s.edge d) = d) (h₂ : ∀ d, s.edge d ≠ d)
    (hχ : Diagram.IsPlanarPairing s.edge)
    (o : (s.diagram h₁ h₂ hχ).Orientation) (c : (s.diagram h₁ h₂ hχ).Component → C)
    (hL : linkCode L = some ⟨s.diagram h₁ h₂ hχ, o, c⟩) (d : Fin s.crossings.length × ZMod 4) :
    c ((s.diagram h₁ h₂ hχ).componentOf d) = s.colour d :=
  LinkPicture.linkCode_colour_componentOf L s hs h₁ h₂ hχ o c hL d

/-- In the link diagram that `linkCode` draws, the strands through two darts of one component
have the same colour: the choice of the first dart of a component, at which `linkCode` reads
its colour, does not matter. -/
theorem colour_eq_of_componentOf_eq
    (L : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit)
    (s : LinkState C) (hs : s = (draw L [] (0, [], fun x => x, [], true)).2)
    (h₁ : ∀ d, s.edge (s.edge d) = d) (h₂ : ∀ d, s.edge d ≠ d)
    (hχ : Diagram.IsPlanarPairing s.edge)
    (hL : (linkCode L).isSome = true) (d e : Fin s.crossings.length × ZMod 4)
    (hde : (s.diagram h₁ h₂ hχ).componentOf d = (s.diagram h₁ h₂ hχ).componentOf e) :
    s.colour d = s.colour e := by
  subst hs
  have hok : (draw L [] (0, [], fun x => x, [], true)).2.ok = true := by
    by_contra hne
    have h0 : linkCode L = none := LinkPicture.toCode_eq_none _ _ (by simpa using hne)
    rw [h0] at hL
    exact absurd hL (by simp)
  rw [← LinkPicture.componentColour_draw L hok h₁ h₂ hχ d,
    ← LinkPicture.componentColour_draw L hok h₁ h₂ hχ e, hde]

/-- A diagram that starts with a coupon draws no link diagram. -/
theorem linkCode_coupon_comp (f : RibbonDiagramB.obj (C := C) FreeMonoidalCategory.unit ⟶
      RibbonDiagramB.obj FreeMonoidalCategory.unit)
    (L : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit) :
    linkCode ((RibbonDiagramB.coupon _ _ f).comp L) = none := by
  apply LinkPicture.toCode_eq_none
  by_contra h
  have h' := LinkPicture.ok_of_draw_ok L _ _ (Bool.eq_true_of_not_eq_false h)
  exact absurd h' (by simp [draw, LinkState.ok])

/-- A diagram that ends with a coupon draws no link diagram. -/
theorem linkCode_comp_coupon (f : RibbonDiagramB.obj (C := C) FreeMonoidalCategory.unit ⟶
      RibbonDiagramB.obj FreeMonoidalCategory.unit)
    (L : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit) :
    linkCode (L.comp (RibbonDiagramB.coupon _ _ f)) = none :=
  LinkPicture.toCode_eq_none _ _ rfl

/-- A circle that carries a coupon draws no link diagram, whatever the category. -/
theorem linkCode_couponLoop (V : C) (f : V ⟶ V) : linkCode (couponLoop V f) = none :=
  LinkPicture.toCode_eq_none _ _ rfl

/-! ### Closed diagrams without coupons draw link diagrams -/

/-- The diagram has no coupon. -/
def NoCoupon : {X Y : FreeMonoidalCategory (C × Bool)} → RibbonDiagramB C X Y → Prop
  | _, _, RibbonDiagramB.id _ => True
  | _, _, RibbonDiagramB.comp f g => NoCoupon f ∧ NoCoupon g
  | _, _, RibbonDiagramB.tensor f g => NoCoupon f ∧ NoCoupon g
  | _, _, RibbonDiagramB.struct _ => True
  | _, _, RibbonDiagramB.crossing _ _ => True
  | _, _, RibbonDiagramB.crossingInv _ _ => True
  | _, _, RibbonDiagramB.twist _ => True
  | _, _, RibbonDiagramB.twistInv _ => True
  | _, _, RibbonDiagramB.cup _ => True
  | _, _, RibbonDiagramB.cap _ => True
  | _, _, RibbonDiagramB.coupon _ _ _ => False

/-- The diagrams without coupons are those of the lemmas on the swept picture. -/
theorem noCoupon_iff {X Y : FreeMonoidalCategory (C × Bool)} (f : RibbonDiagramB C X Y) :
    NoCoupon f ↔ LinkPicture.NoCoupon f := by
  induction f with
  | id X => exact Iff.rfl
  | comp f g ihf ihg => exact and_congr ihf ihg
  | tensor f g ihf ihg => exact and_congr ihf ihg
  | struct f => exact Iff.rfl
  | crossing X Y => exact Iff.rfl
  | crossingInv X Y => exact Iff.rfl
  | twist X => exact Iff.rfl
  | twistInv X => exact Iff.rfl
  | cup V => exact Iff.rfl
  | cap V => exact Iff.rfl
  | coupon X Y f => exact Iff.rfl

/-- A closed diagram draws a link diagram exactly when it has no coupon: in the picture of a
closed diagram without coupons the arcs join the ends of the crossings in pairs, compatibly with
the directions, and cut out the number of faces that Euler's formula gives for a picture in the
plane.  So `linkCode` has the value `none` on the diagrams with a coupon only. -/
theorem linkCode_isSome_iff
    (L : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit) :
    (linkCode L).isSome = true ↔ NoCoupon L :=
  (LinkPicture.linkCode_isSome_iff L).trans (noCoupon_iff L).symm

end General

/-- The first colour. -/
abbrev red : ColoredUnit ℤ := ⟨true⟩

/-- The second colour. -/
abbrev blue : ColoredUnit ℤ := ⟨false⟩

/-! ### A picture that is not in the plane -/

/-- One crossing whose two strands, both directed upwards, come back to it from above at the
opposite ends: the arcs join the ends of the crossing in pairs, compatibly with the directions,
but they cut out one face only, where one crossing in the plane cuts out three.  This is a
crossing drawn on a torus: the conditions on the pairing of the ends do not make a picture one
in the plane, and no diagram draws this picture. -/
theorem edge_torusCrossing :
    (∀ d, LinkState.edge (C := ColoredUnit ℤ)
        (2, [((0, red, true), (1, red, true), 0, 1, false)], fun x => x, [], true)
        (LinkState.edge (2, [((0, red, true), (1, red, true), 0, 1, false)], fun x => x, [], true)
          d) = d) ∧
      (∀ d, LinkState.edge (C := ColoredUnit ℤ)
        (2, [((0, red, true), (1, red, true), 0, 1, false)], fun x => x, [], true) d ≠ d) ∧
      (∀ d, LinkState.out (C := ColoredUnit ℤ)
          (2, [((0, red, true), (1, red, true), 0, 1, false)], fun x => x, [], true)
          (LinkState.edge (2, [((0, red, true), (1, red, true), 0, 1, false)], fun x => x, [],
            true) d) =
        !LinkState.out (C := ColoredUnit ℤ)
          (2, [((0, red, true), (1, red, true), 0, 1, false)], fun x => x, [], true) d) ∧
      ¬ Diagram.IsPlanarPairing (LinkState.edge (C := ColoredUnit ℤ)
        (2, [((0, red, true), (1, red, true), 0, 1, false)], fun x => x, [], true)) := by
  decide +kernel

/-! ### Unknots -/

/-- A circle with one crossing in which the strand directed upwards passes over is drawn as the
standard diagram of the unknot with one negative curl. -/
theorem linkCode_curlNeg :
    ∃ x ∈ linkCode (curlNeg red), x.1.Iso Diagram.Example.kinkNeg ∧ x.1.writhe x.2.1 = -1 := by
  refine ⟨_, LinkPicture.linkCode_eq_of_noCoupon _ (by decide +kernel), ?_⟩
  decide +kernel

/-- The circle with the opposite crossing is drawn as the standard diagram of the unknot with
one positive curl. -/
theorem linkCode_curlPos :
    ∃ x ∈ linkCode (curlPos red), x.1.Iso Diagram.Example.kink ∧ x.1.writhe x.2.1 = 1 := by
  refine ⟨_, LinkPicture.linkCode_eq_of_noCoupon _ (by decide +kernel), ?_⟩
  decide +kernel

/-- The strand `(V, +)` of the cup is directed upwards: in the circle with one positive curl it
arrives at the crossing at the bottom left end and leaves it at the top right end. -/
theorem linkCode_curlPos_out :
    ∃ x ∈ linkCode (curlPos red), ∀ d : x.1.Dart, d.1.val = 0 →
      (d.2 = 0 → x.2.1.out d = false) ∧ (d.2 = 2 → x.2.1.out d = true) := by
  refine ⟨_, LinkPicture.linkCode_eq_of_noCoupon _ (by decide +kernel), ?_⟩
  decide +kernel

/-- A cap drawn directly above a cup closes the arc of the cup into a circle without crossings:
the result is the round circle with the colour of the cup. -/
theorem toCode_cup_cap :
    ∃ x ∈ (draw (RibbonDiagramB.cap red)
          (draw (RibbonDiagramB.cup red) [] (0, [], fun x => x, [], true)).1
          (draw (RibbonDiagramB.cup red) [] (0, [], fun x => x, [], true)).2).2.toCode
          (fun _ => by decide),
      x.1.Iso Diagram.Example.unknot ∧ ∀ a, (x.2.2 a).color = true := by
  decide +kernel

/-- The circle closed by a cap directly above a cup is run through clockwise, since the arc of a
cup is directed upwards at its left end. -/
theorem toCode_cup_cap_loopDir :
    ∃ x ∈ (draw (RibbonDiagramB.cap red)
          (draw (RibbonDiagramB.cup red) [] (0, [], fun x => x, [], true)).1
          (draw (RibbonDiagramB.cup red) [] (0, [], fun x => x, [], true)).2).2.toCode
          (fun _ => by decide),
      x.1.numCrossings = 0 ∧ x.1.loops = 1 ∧ ∀ i, x.2.1.loopDir i = false := by
  decide +kernel

/-- The same circle closed after the strands of another colour have crossed: the circle keeps
its colour, and the other component keeps the other one. -/
theorem toCode_cup_cap_colour :
    ∃ x ∈ (draw (RibbonDiagramB.cap blue)
          (draw (RibbonDiagramB.cup blue) []
            (draw (curlPos red) [] (0, [], fun x => x, [], true)).2).1
          (draw (RibbonDiagramB.cup blue) []
            (draw (curlPos red) [] (0, [], fun x => x, [], true)).2).2).2.toCode
          (fun _ => by decide +kernel),
      x.1.numCrossings = 1 ∧ x.1.loops = 1 ∧
        ∀ a, (x.2.2 a).color = true ↔ ∃ d, a = x.1.componentOf d := by
  decide +kernel

/-- A circle without crossings is not the picture of a closed diagram of the unknot, which needs
a crossing: the diagram drawn for the circle with one positive curl has no circle without
crossings.  Such a circle arises only when a cap is drawn directly above a cup, and it is then
run through clockwise, since the arc of a cup is directed upwards at its left end. -/
theorem linkCode_curlPos_loops_and_toCode_cup_cap_loopDir :
    (∃ x ∈ linkCode (curlPos red), x.1.numCrossings = 1 ∧ x.1.loops = 0) ∧
      ∃ x ∈ (draw (RibbonDiagramB.cap red)
          (draw (RibbonDiagramB.cup red) [] (0, [], fun x => x, [], true)).1
          (draw (RibbonDiagramB.cup red) [] (0, [], fun x => x, [], true)).2).2.toCode
          (fun _ => by decide),
        x.1.numCrossings = 0 ∧ x.1.loops = 1 ∧ ∀ i, x.2.1.loopDir i = false := by
  refine ⟨⟨_, LinkPicture.linkCode_eq_of_noCoupon _ (by decide +kernel), ?_⟩, ?_⟩ <;>
    decide +kernel

/-- The closure of a single strand is a diagram of one component with two crossings, a positive
and a negative one, and four faces: the closing arc does not change the framing. -/
theorem linkCode_unknot :
    ∃ x ∈ linkCode (unknot red), x.1.numCrossings = 2 ∧ x.1.numFaces = 4 ∧
      x.1.numComponentsB = 1 ∧ x.1.writhe x.2.1 = 0 := by
  refine ⟨_, LinkPicture.linkCode_eq_of_noCoupon _ (by decide +kernel), ?_⟩
  decide +kernel

/-- The closure of a full twist has framing `1`: a full twist is drawn as a positive curl. -/
theorem linkCode_unknotTwist :
    ∃ x ∈ linkCode (unknotTwist red), x.1.numCrossings = 3 ∧ x.1.numFaces = 5 ∧
      ∀ p : x.1.Component × x.1.Component, x.1.linkingMatrix x.2.1 p.1 p.2 = 1 := by
  refine ⟨_, LinkPicture.linkCode_eq_of_noCoupon _ (by decide +kernel), ?_⟩
  decide +kernel

/-- The closure of the opposite full twist has framing `-1`. -/
theorem linkCode_unknotTwistInv :
    ∃ x ∈ linkCode (unknotTwistInv red), x.1.numCrossings = 3 ∧
      ∀ p : x.1.Component × x.1.Component, x.1.linkingMatrix x.2.1 p.1 p.2 = -1 := by
  refine ⟨_, LinkPicture.linkCode_eq_of_noCoupon _ (by decide +kernel), ?_⟩
  decide +kernel

/-- A full twist of the band of the two strands of a cup does not change the framing: its two
positive curls cancel against its two crossings, which are negative because the two strands run
in opposite directions; the diagram has eight faces and one component. -/
theorem linkCode_unknotBand :
    ∃ x ∈ linkCode (unknotBand red), x.1.numCrossings = 6 ∧ x.1.numFaces = 8 ∧
      x.1.numComponentsB = 1 ∧ x.1.writhe x.2.1 = 0 := by
  refine ⟨_, LinkPicture.linkCode_eq_of_noCoupon _ (by decide +kernel), ?_⟩
  decide +kernel

open MonoidalCategory in
/-- A strand coloured `V` that turns back twice on its way up: a cup is drawn on the left of the
strand, a cap joins the strand to the right end of the cup, and the strand goes on upwards from
the left end of the cup. -/
def zigzag (V : ColoredUnit ℤ) : RibbonDiagramB (ColoredUnit ℤ) (pos V) (pos V) :=
  (RibbonDiagramB.struct (λ_ (pos V)).inv).comp
    ((((RibbonDiagramB.cup V).tensor (RibbonDiagramB.id (pos V))).comp
        (RibbonDiagramB.struct (α_ (pos V) (neg V) (pos V)).hom)).comp
      (((RibbonDiagramB.id (pos V)).tensor (RibbonDiagramB.cap V)).comp
        (RibbonDiagramB.struct (ρ_ (pos V)).hom)))

/-- Turning back does not change the link: the closure of a strand that turns back four times,
by two cups and two caps, is drawn as the closure of a single strand is, a diagram of one
component with two crossings, four faces and writhe `0`.  The second cap joins an arc that the
first cap has already joined to another arc. -/
theorem linkCode_unknotZigzag :
    ∃ x ∈ linkCode (closure ((zigzag red).comp (zigzag red))), x.1.numCrossings = 2 ∧
      x.1.numFaces = 4 ∧ x.1.numComponentsB = 1 ∧ x.1.writhe x.2.1 = 0 := by
  refine ⟨_, LinkPicture.linkCode_eq_of_noCoupon _ (by decide +kernel), ?_⟩
  decide +kernel

/-- The state sum for the Conway potential function of the diagrams drawn for the unknot is
`1`, whatever the framing, so that their potential is `1 / (t - t⁻¹)`: here at `t = 2`, from
every base arc. -/
theorem potentialSum_linkCode_unknot :
    (∃ x ∈ linkCode (curlNeg red), ∀ d,
        LinkPoly.potentialSum x.1 x.2.1 (fun _ => LinkPoly.Directed.twoQ) (Sum.inl d) = 1) ∧
      (∃ x ∈ linkCode (unknot red), ∀ d,
        LinkPoly.potentialSum x.1 x.2.1 (fun _ => LinkPoly.Directed.twoQ) (Sum.inl d) = 1) ∧
      ∃ x ∈ linkCode (unknotTwist red), ∀ d, d.1.val = 0 →
        LinkPoly.potentialSum x.1 x.2.1 (fun _ => LinkPoly.Directed.twoQ) (Sum.inl d) = 1 := by
  refine ⟨⟨_, LinkPicture.linkCode_eq_of_noCoupon _ (by decide +kernel), ?_⟩,
    ⟨_, LinkPicture.linkCode_eq_of_noCoupon _ (by decide +kernel), ?_⟩,
    ⟨_, LinkPicture.linkCode_eq_of_noCoupon _ (by decide +kernel), ?_⟩⟩ <;>
    decide +kernel

/-! ### Hopf links -/

/-- The closure of the double crossing of two strands directed upwards is a diagram of two
components with linking number `1` and framings `0`: the crossing of a diagram is positive on
strands directed upwards. -/
theorem linkCode_hopf :
    ∃ x ∈ linkCode (hopf red blue), x.1.numCrossings = 6 ∧ x.1.numComponentsB = 2 ∧
      ∀ p : x.1.Component × x.1.Component,
        x.1.linkingMatrix x.2.1 p.1 p.2 = if p.1 = p.2 then 0 else 1 := by
  refine ⟨_, LinkPicture.linkCode_eq_of_noCoupon _ (by decide +kernel), ?_⟩
  decide +kernel

/-- The closure of the opposite double crossing has linking number `-1`. -/
theorem linkCode_hopfNeg :
    ∃ x ∈ linkCode (hopfNeg red blue),
      ∀ p : x.1.Component × x.1.Component,
        x.1.linkingMatrix x.2.1 p.1 p.2 = if p.1 = p.2 then 0 else -1 := by
  refine ⟨_, LinkPicture.linkCode_eq_of_noCoupon _ (by decide +kernel), ?_⟩
  decide +kernel

/-- Reversing the direction of one of the two strands changes the sign of the linking number:
the crossing of a diagram is negative on a strand directed upwards and a strand directed
downwards. -/
theorem linkCode_hopfDown :
    ∃ x ∈ linkCode (hopfDown red blue),
      ∀ p : x.1.Component × x.1.Component,
        x.1.linkingMatrix x.2.1 p.1 p.2 = if p.1 = p.2 then 0 else -1 := by
  refine ⟨_, LinkPicture.linkCode_eq_of_noCoupon _ (by decide +kernel), ?_⟩
  decide +kernel

/-- The colours of the components.  In the diagram drawn for the Hopf link with components of
the two colours, the strand of the first colour passes over at the first crossing: its component
has the first colour, and the other component has the second colour. -/
theorem linkCode_hopf_colour :
    ∃ x ∈ linkCode (hopf red blue),
      ∀ e : x.1.Dart, e.1.val = 0 → x.1.isOver e = true →
        ∀ a, (x.2.2 a).color = true ↔ a = x.1.componentOf e := by
  refine ⟨_, LinkPicture.linkCode_eq_of_noCoupon _ (by decide +kernel), ?_⟩
  decide +kernel

/-- The same with the two colours exchanged. -/
theorem linkCode_hopf_colour_swap :
    ∃ x ∈ linkCode (hopf blue red),
      ∀ e : x.1.Dart, e.1.val = 0 → x.1.isOver e = true →
        ∀ a, (x.2.2 a).color = false ↔ a = x.1.componentOf e := by
  refine ⟨_, LinkPicture.linkCode_eq_of_noCoupon _ (by decide +kernel), ?_⟩
  decide +kernel

/-- The finished picture of the Hopf link with components of the two colours. -/
abbrev hopfPicture : LinkState (ColoredUnit ℤ) :=
  (draw (hopf red blue) [] (0, [], fun x => x, [], true)).2

/-- The colour of a component does not depend on the dart at which it is read: in the picture
of the Hopf link the arcs join the ends of the crossings in pairs and cut out eight faces, as
Euler's formula asks of six crossings in one piece, and the strand through every dart has the
colour of the component of the dart. -/
theorem colour_hopfPicture :
    ∃ (h : (∀ d, hopfPicture.edge (hopfPicture.edge d) = d) ∧ ∀ d, hopfPicture.edge d ≠ d)
      (hχ : Diagram.IsPlanarPairing hopfPicture.edge),
      ∀ d, (hopfPicture.colour d).color =
        (hopfPicture.componentColour h.1 h.2 hχ
          ((hopfPicture.diagram h.1 h.2 hχ).componentOf d)).color := by
  refine ⟨⟨LinkPicture.edge_edge_draw _ (by decide +kernel),
    LinkPicture.edge_ne_draw _ (by decide +kernel)⟩, isPlanarPairing_draw _ (by decide +kernel), ?_⟩
  decide +kernel

/-- The Hopf link drawn with four crossings: a diagram with six faces and two components, with
linking number `1` and framings `-1`, whose Conway potential function is `1`: the state sum from
a base arc with the variable `2` is `2 - 1 / 2`. -/
theorem linkCode_hopfClasp :
    ∃ x ∈ linkCode (hopfClasp red blue), x.1.numCrossings = 4 ∧ x.1.numFaces = 6 ∧
      x.1.numComponentsB = 2 ∧
      (∀ p : x.1.Component × x.1.Component,
        x.1.linkingMatrix x.2.1 p.1 p.2 = if p.1 = p.2 then -1 else 1) ∧
      ∀ d, d.1.val = 0 → d.2 = 0 → LinkPoly.potentialSum x.1 x.2.1
        (fun e => if x.1.componentOf e = x.1.componentOf d then LinkPoly.Directed.twoQ
          else LinkPoly.Directed.threeQ) (Sum.inl d) = 2 - 1 / 2 := by
  refine ⟨_, LinkPicture.linkCode_eq_of_noCoupon _ (by decide +kernel), ?_⟩
  decide +kernel

/-- The Hopf link with the opposite clasp: linking number `-1` and Conway potential function
`-1`, the state sum from a base arc with the variable `2` being `-(2 - 1 / 2)`. -/
theorem linkCode_hopfClaspNeg :
    ∃ x ∈ linkCode (hopfClaspNeg red blue), x.1.numCrossings = 4 ∧
      (∀ p : x.1.Component × x.1.Component,
        x.1.linkingMatrix x.2.1 p.1 p.2 = -1) ∧
      ∀ d, d.1.val = 0 → d.2 = 0 → LinkPoly.potentialSum x.1 x.2.1
        (fun e => if x.1.componentOf e = x.1.componentOf d then LinkPoly.Directed.twoQ
          else LinkPoly.Directed.threeQ) (Sum.inl d) = -(2 - 1 / 2) := by
  refine ⟨_, LinkPicture.linkCode_eq_of_noCoupon _ (by decide +kernel), ?_⟩
  decide +kernel

/-! ### Split links -/

/-- Two circles side by side: two components with linking number `0`, and the state sums for
the Conway potential function of a split link are `0`. -/
theorem linkCode_unlinkClasp :
    ∃ x ∈ linkCode (unlinkClasp red blue), x.1.numCrossings = 2 ∧ x.1.numComponentsB = 2 ∧
      (∀ p : x.1.Component × x.1.Component,
        x.1.linkingMatrix x.2.1 p.1 p.2 = if p.1 = p.2 then -1 else 0) ∧
      ∀ d, LinkPoly.potentialSum x.1 x.2.1 (fun _ => LinkPoly.Directed.twoQ) (Sum.inl d) = 0 := by
  refine ⟨_, LinkPicture.linkCode_eq_of_noCoupon _ (by decide +kernel), ?_⟩
  decide +kernel

/-- A band of two strands that crosses over another band of two strands: the diagram has six
crossings and eight faces, and the two circles have linking number `0`. -/
theorem linkCode_slide :
    ∃ x ∈ linkCode (slide red blue), x.1.numCrossings = 6 ∧ x.1.numFaces = 8 ∧
      x.1.numComponentsB = 2 ∧
      ∀ p : x.1.Component × x.1.Component,
        x.1.linkingMatrix x.2.1 p.1 p.2 = if p.1 = p.2 then -1 else 0 := by
  refine ⟨_, LinkPicture.linkCode_eq_of_noCoupon _ (by decide +kernel), ?_⟩
  decide +kernel

open MonoidalCategory in
/-- Two circles coloured `V` and `W`: the right strand of a cup coloured `V` crosses over the band
of the two strands of a cup coloured `W` and comes back over it, and then each circle is closed
by a crossing of its two strands and a cap. -/
def overBand (V W : ColoredUnit ℤ) :
    RibbonDiagramB (ColoredUnit ℤ) FreeMonoidalCategory.unit FreeMonoidalCategory.unit :=
  (RibbonDiagramB.struct (λ_ (𝟙_ (FreeMonoidalCategory (ColoredUnit ℤ × Bool)))).inv).comp
    (((RibbonDiagramB.cup V).tensor (RibbonDiagramB.cup W)).comp
      ((RibbonDiagramB.struct (α_ (pos V) (neg V) ((pos W).tensor (neg W))).hom).comp
        (((RibbonDiagramB.id (pos V)).tensor
            ((RibbonDiagramB.crossing (neg V) ((pos W).tensor (neg W))).comp
              (RibbonDiagramB.crossingInv (neg V) ((pos W).tensor (neg W))))).comp
          ((RibbonDiagramB.struct (α_ (pos V) (neg V) ((pos W).tensor (neg W))).inv).comp
            ((((RibbonDiagramB.crossing (pos V) (neg V)).comp (RibbonDiagramB.cap V)).tensor
                ((RibbonDiagramB.crossing (pos W) (neg W)).comp (RibbonDiagramB.cap W))).comp
              (RibbonDiagramB.struct
                (λ_ (𝟙_ (FreeMonoidalCategory (ColoredUnit ℤ × Bool)))).hom))))))

/-- A strand that crosses over a band of two strands and comes back over it does not link the two
circles: the diagram has six crossings and eight faces, and the linking number is `0`.  Here a
row of one strand crosses a row of two strands, in `crossing` and then in `crossingInv`. -/
theorem linkCode_overBand :
    ∃ x ∈ linkCode (overBand red blue), x.1.numCrossings = 6 ∧ x.1.numFaces = 8 ∧
      x.1.numComponentsB = 2 ∧
      ∀ p : x.1.Component × x.1.Component,
        x.1.linkingMatrix x.2.1 p.1 p.2 = if p.1 = p.2 then -1 else 0 := by
  refine ⟨_, LinkPicture.linkCode_eq_of_noCoupon _ (by decide +kernel), ?_⟩
  decide +kernel

/-! ### Trefoils -/

/-- The closure of three crossings of two strands directed upwards is a diagram of a knot with
seven crossings and framing `3`. -/
theorem linkCode_trefoilRight :
    ∃ x ∈ linkCode (trefoilRight red), x.1.numCrossings = 7 ∧ x.1.numComponentsB = 1 ∧
      x.1.writhe x.2.1 = 3 := by
  refine ⟨_, LinkPicture.linkCode_eq_of_noCoupon _ (by decide +kernel), ?_⟩
  decide +kernel

/-- The closure of three opposite crossings has framing `-3`. -/
theorem linkCode_trefoilLeft :
    ∃ x ∈ linkCode (trefoilLeft red), x.1.numCrossings = 7 ∧ x.1.writhe x.2.1 = -3 := by
  refine ⟨_, LinkPicture.linkCode_eq_of_noCoupon _ (by decide +kernel), ?_⟩
  decide +kernel

/-! ### Bands whose two strands are told apart afterwards -/

open MonoidalCategory in
/-- Two circles coloured `V` and `W` side by side: the right strand of the cup coloured `V` and
the left strand of the cup coloured `W` form a band, which gets the opposite full twist, and
then each circle is closed by a crossing of its two strands and a cap. -/
def twistedPair (V W : ColoredUnit ℤ) :
    RibbonDiagramB (ColoredUnit ℤ) FreeMonoidalCategory.unit FreeMonoidalCategory.unit :=
  (RibbonDiagramB.struct (λ_ (𝟙_ (FreeMonoidalCategory (ColoredUnit ℤ × Bool)))).inv).comp
    (((RibbonDiagramB.cup V).tensor (RibbonDiagramB.cup W)).comp
      ((RibbonDiagramB.struct (α_ (pos V) (neg V) ((pos W).tensor (neg W))).hom).comp
        (((RibbonDiagramB.id (pos V)).tensor
            ((RibbonDiagramB.struct (α_ (neg V) (pos W) (neg W)).inv).comp
              (((RibbonDiagramB.twistInv ((neg V).tensor (pos W))).tensor
                  (RibbonDiagramB.id (neg W))).comp
                (RibbonDiagramB.struct (α_ (neg V) (pos W) (neg W)).hom)))).comp
          ((RibbonDiagramB.struct (α_ (pos V) (neg V) ((pos W).tensor (neg W))).inv).comp
            ((((RibbonDiagramB.crossing (pos V) (neg V)).comp (RibbonDiagramB.cap V)).tensor
                ((RibbonDiagramB.crossing (pos W) (neg W)).comp (RibbonDiagramB.cap W))).comp
              (RibbonDiagramB.struct
                (λ_ (𝟙_ (FreeMonoidalCategory (ColoredUnit ℤ × Bool)))).hom))))))

/-- The opposite full twist of a band of two strands of two circles links the circles: each
strand gets a negative curl, and the two crossings of the strands with each other are positive,
because the strands run in opposite directions.  With the closing crossings the framings are
`-2` and the linking number is `1`, in a diagram with six crossings and eight faces.  Each
strand leaves the twist in the place in which it arrived, so that each circle closes up. -/
theorem linkCode_twistedPair :
    ∃ x ∈ linkCode (twistedPair red blue), x.1.numCrossings = 6 ∧ x.1.numFaces = 8 ∧
      x.1.numComponentsB = 2 ∧
      ∀ p : x.1.Component × x.1.Component,
        x.1.linkingMatrix x.2.1 p.1 p.2 = if p.1 = p.2 then -2 else 1 := by
  refine ⟨_, LinkPicture.linkCode_eq_of_noCoupon _ (by decide +kernel), ?_⟩
  decide +kernel

open MonoidalCategory in
/-- A circle coloured `W` between the two strands of a cup coloured `V`: the band of the two
strands of the cup coloured `W` crosses over the right strand of the cup coloured `V`, which
then comes back over the band, and then each circle is closed by a crossing of its two strands
and a cap. -/
def bandOver (V W : ColoredUnit ℤ) :
    RibbonDiagramB (ColoredUnit ℤ) FreeMonoidalCategory.unit FreeMonoidalCategory.unit :=
  (RibbonDiagramB.cup V).comp
    (((RibbonDiagramB.id (pos V)).tensor
        ((RibbonDiagramB.struct (λ_ (neg V)).inv).comp
          (((RibbonDiagramB.cup W).tensor (RibbonDiagramB.id (neg V))).comp
            ((RibbonDiagramB.crossing ((pos W).tensor (neg W)) (neg V)).comp
              ((RibbonDiagramB.crossing (neg V) ((pos W).tensor (neg W))).comp
                ((((RibbonDiagramB.crossing (pos W) (neg W)).comp
                      (RibbonDiagramB.cap W)).tensor (RibbonDiagramB.id (neg V))).comp
                  (RibbonDiagramB.struct (λ_ (neg V)).hom))))))).comp
      ((RibbonDiagramB.crossing (pos V) (neg V)).comp (RibbonDiagramB.cap V)))

/-- A band of two strands that crosses over a strand, which then comes back over the band, does
not link the two circles: the diagram has six crossings and eight faces, and the linking number
is `0`.  Here a row of two strands crosses a row of one strand and is then crossed by it, so
that the strand meets the two strands of the band in the order in which they left the first
crossing. -/
theorem linkCode_bandOver :
    ∃ x ∈ linkCode (bandOver red blue), x.1.numCrossings = 6 ∧ x.1.numFaces = 8 ∧
      x.1.numComponentsB = 2 ∧
      ∀ p : x.1.Component × x.1.Component,
        x.1.linkingMatrix x.2.1 p.1 p.2 = if p.1 = p.2 then -1 else 0 := by
  refine ⟨_, LinkPicture.linkCode_eq_of_noCoupon _ (by decide +kernel), ?_⟩
  decide +kernel

end LinkCodeSanity

end RibbonDiagramB
