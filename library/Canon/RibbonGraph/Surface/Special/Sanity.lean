import Canon.RibbonGraph.Surface.Special
import Canon.Lemmas.RibbonGraph.StackLaws
import Canon.Lemmas.RibbonGraph.Surface.Special
import Canon.Published5.RibbonIsotopy.Sanity
import Canon.Lemmas.Checks.SkeinCategory.Laws
import Canon.Lemmas.RibbonGraph.Surface.FigureEq

/-!
# Tests for special ribbon graphs

The diagrams of a special ribbon graph between the framed sets of points `A` and `B` are the
diagrams from `A.neg` to `B.neg`, the sets with their signs reversed.

* The class: every diagram of a special ribbon graph has special coupons only, so the condition
  does not depend on the diagram taken; the class of a diagram is a special ribbon graph exactly
  when the diagram is special; two special ribbon graphs are equal exactly when their diagrams
  are isotopic, so they are equal when their diagrams draw the same figure.
* The number `N`: a ribbon graph without coupons is special for every number, and a ribbon
  graph with a coupon is special for one number at most.
* The signs: a point of `A` on the bottom or of `B` on the top is positive exactly when its
  band is directed downwards. On the bottom such a band is outgoing; on the top it is ingoing,
  and there the boundary is `B` with its signs reversed.
* Vertical bands: over every framed set of points they form a special ribbon graph. Over the
  centre of the unit disc, framed along the first axis with the sign `+`, this is the identity
  of the object `1` of the source, for `N = 2`: one band over the centre, directed downwards.
* A coupon with two bands below it, both incoming: drawn over the open square, it is special
  exactly for `N = 2`. Stacking the vertical bands over the two points below it gives another
  figure and the same special ribbon graph.
* Two coupons joined by one band, for `N = 1`: the graph with flat coupons and the graph whose
  coupons are moved sideways and bent are one special ribbon graph.
* The coupon of a morphism, with one incoming and one outgoing band: it is not special for any
  number.
* A coupon with two incoming bands, one on each base: it is not special for any number.
* The theta graph, two coupons joined by three bands: it is special exactly for `N = 3` and
  when the three bands are directed the same way.
* The framing: a round annulus with one full turn is another special ribbon graph than the flat
  annulus.
* Colours: the diagrams of a special ribbon graph have one colouring only.
-/

namespace RibbonGraphB

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace
open Published5 Published5.RibbonIsotopySanity
open scoped _root_.ContDiff Manifold

universe u

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] {U : Opens M} {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U Dot.{0}} {N N' : ℕ}

/-! ### The class -/

/-- Every diagram of a special ribbon graph is special: each of its coupons has `N` bases of
ribbons attached, all directed into the coupon or all directed out of it. So the condition is a
property of the class, whichever diagram of it is taken. -/
theorem SpecialRibbonGraph.isSpecial (R : SpecialRibbonGraph N A B)
    (T : SurfaceDiagram.{0, 0} U A.neg B.neg) (h : R.1 = T.isotopyClass) : T.IsSpecial N :=
  R.isSpecial_of_eq h

/-- The class of a diagram is a special ribbon graph exactly when the diagram is special. -/
theorem specialRibbonGraph_exists_iff (T : SurfaceDiagram.{0, 0} U A.neg B.neg) :
    (∃ R : SpecialRibbonGraph N A B, R.1 = T.isotopyClass) ↔ T.IsSpecial N :=
  exists_specialRibbonGraph_iff

/-- Two special ribbon graphs are equal exactly when their diagrams are isotopic: the second
diagram is obtained from the first by finitely many isotopies fixed on the boundary. -/
theorem SpecialRibbonGraph.eq_iff (R R' : SpecialRibbonGraph N A B)
    (T T' : SurfaceDiagram.{0, 0} U A.neg B.neg) (h : R.1 = T.isotopyClass)
    (h' : R'.1 = T'.isotopyClass) : R = R' ↔ RibbonIsotopic T T' :=
  SpecialRibbonGraph.eq_iff_ribbonIsotopic h h'

/-- Special ribbon graphs whose diagrams draw the same figure are equal: the numbering of the
ribbons and of the coupons and the parametrisations of a diagram do not matter. -/
theorem SpecialRibbonGraph.eq_of_figure_eq (R R' : SpecialRibbonGraph N A B)
    (T T' : SurfaceDiagram.{0, 0} U A.neg B.neg) (h : R.1 = T.isotopyClass)
    (h' : R'.1 = T'.isotopyClass) (hfig : T.figure = T'.figure) : R = R' :=
  (SpecialRibbonGraph.eq_iff_ribbonIsotopic h h').2 (ribbonIsotopic_of_figure_eq hfig)

/-! ### The number `N` -/

/-- A ribbon graph without coupons, a framed tangle, is special for every number. -/
theorem specialRibbonGraph_exists_of_coupons_eq_zero (T : SurfaceDiagram.{0, 0} U A.neg B.neg)
    (h : T.graph.coupons = 0) (N : ℕ) : ∃ R : SpecialRibbonGraph N A B, R.1 = T.isotopyClass :=
  exists_specialRibbonGraph_iff.2 (SurfaceDiagram.isSpecial_of_coupons_eq_zero h N)

/-- A ribbon graph with a coupon is special for one number at most: the number of the bands of
its coupons. -/
theorem SpecialRibbonGraph.eq_of_coupons_ne_zero (R : SpecialRibbonGraph N A B)
    (R' : SpecialRibbonGraph N' A B) (T : SurfaceDiagram.{0, 0} U A.neg B.neg)
    (h : R.1 = T.isotopyClass) (h' : R'.1 = T.isotopyClass) (hc : T.graph.coupons ≠ 0) :
    N = N' :=
  (((forall_isSpecialCoupon_iff _ N).1 (R.isSpecial_of_eq h)).1 _
      ⟨⟨0, Nat.pos_of_ne_zero hc⟩, rfl⟩).1.symm.trans
    (((forall_isSpecialCoupon_iff _ N').1 (R'.isSpecial_of_eq h')).1 _
      ⟨⟨0, Nat.pos_of_ne_zero hc⟩, rfl⟩).1

/-! ### The signs -/

/-- The signs of the boundary points. In a diagram of a special ribbon graph between `A` and
`B`, take a free base of a band over a point of `A` on the bottom or of `B` on the top. The
point is positive exactly when the band is directed downwards there. On the bottom such a band
is outgoing: it leaves `U × [0, 1]`. On the top it is ingoing, and there the boundary is `B`
with its signs reversed. -/
theorem SpecialRibbonGraph.sign_eq (R : SpecialRibbonGraph N A B)
    (T : SurfaceDiagram.{0, 0} U A.neg B.neg) (_h : R.1 = T.isotopyClass) (top : Bool)
    (a : TangentBundle 𝓘(ℝ, ℝ × ℝ) M × Dot.{0} × Bool) (ha : a ∈ (if top then B else A).pts)
    (b : Fin T.graph.ribbons × Bool) (hb : T.graph.IsFree b)
    (hs : T.strand b.1 (level b.2) = (a.1.proj, level top)) :
    a.2.2 = !T.graph.upward b top :=
  T.sign_eq_not_upward top ha hb hs

/-! ### Vertical bands -/

/-- The vertical bands over a framed set of points form a special ribbon graph, for every
number: they have no coupon. -/
theorem specialRibbonGraph_verticals (X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U Dot.{0}) (N : ℕ) :
    ∃ R : SpecialRibbonGraph N X X, R.1 = (SurfaceDiagram.verticals.{0, 0} X.neg).isotopyClass :=
  exists_specialRibbonGraph_iff.2 (SurfaceDiagram.isSpecial_of_coupons_eq_zero rfl N)

/-- The identity of the object `1` for `N = 2`: over the centre of the open unit disc, framed
along the first axis with the sign `+`, the vertical band is a special ribbon graph. It has no
coupon and one band, which runs over the centre and is directed downwards, from its top base at
the height `1` to its bottom base at the height `0`: out of the thickened disc at the bottom
and into it at the top. -/
theorem specialRibbonGraph_unitDisc_identity (X : Dot.{0}) :
    (unitDiscOpens : Set (ℝ × ℝ)) = {p | p.1 ^ 2 + p.2 ^ 2 < 1} ∧
      (SurfaceBoundary.unitDiscOne X).pts =
        {((⟨0, ((1 : ℝ), (0 : ℝ))⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)), X, true)} ∧
      ∃ R : SpecialRibbonGraph 2 (SurfaceBoundary.unitDiscOne X) (SurfaceBoundary.unitDiscOne X),
        R.1 = (SurfaceDiagram.verticals.{0, 0} (SurfaceBoundary.unitDiscOne X).neg).isotopyClass ∧
          (SurfaceDiagram.verticals.{0, 0} (SurfaceBoundary.unitDiscOne X).neg).graph.coupons = 0 ∧
          (SurfaceDiagram.verticals.{0, 0} (SurfaceBoundary.unitDiscOne X).neg).graph.ribbons = 1 ∧
          ∀ r s,
            (SurfaceDiagram.verticals.{0, 0} (SurfaceBoundary.unitDiscOne X).neg).strand r s =
                (0, s) ∧
              (SurfaceDiagram.verticals.{0, 0} (SurfaceBoundary.unitDiscOne X).neg).graph.dir r =
                false :=
  ⟨rfl, rfl, (specialRibbonGraph_verticals (SurfaceBoundary.unitDiscOne X) 2).imp fun _ hR =>
    ⟨hR, rfl, SurfaceDiagram.verticals_of_pts_eq_singleton.{0, 0} (ε := false)
      (SurfaceBoundary.neg_pts_of_eq_singleton (A := SurfaceBoundary.unitDiscOne X)
        (ε := true) rfl)⟩⟩

/-! ### Coupons -/

/-- A coupon with two bands below it, both directed into it: drawn over the open square, it is
a diagram of ribbon graphs that are special exactly for `N = 2`. -/
theorem specialRibbonGraph_fork_iff {X Y : Dot.{0}} (f : X ⊗ Y ⟶ Dot.pt)
    {B₀ : Boundary Dot.{0}} (hB : B₀.pts = ∅) :
    ∃ (A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) openSquareOpens Dot.{0})
      (T : SurfaceDiagram.{0, 0} openSquareOpens A.neg B.neg),
      T.graph = forkGraph false ∧ T.figure = (Diagram.fork f hB).toSurface.figure ∧
        ∀ N, (∃ R : SpecialRibbonGraph N A B, R.1 = T.isotopyClass) ↔ N = 2 :=
  (Diagram.fork f hB).toSurface.exists_neg_of_isSpecial_iff fun N =>
    (forall_congr' fun c => forkGraph_isSpecialCoupon_iff N c).trans ⟨fun h => h 0, fun h _ => h⟩

/-- The vertical bands over the two points can be stacked below the coupon with two incoming
bands. Such a stack draws another figure than the coupon alone, the coupon sitting higher, and
it is the same special ribbon graph for `N = 2`: the stack is isotopic to the coupon. -/
theorem specialRibbonGraph_fork_stack {X Y : Dot.{0}} (f : X ⊗ Y ⟶ Dot.pt)
    {B₀ : Boundary Dot.{0}} (hB : B₀.pts = ∅) :
    ∃ (S : Diagram (forkBoundary X Y 1 one_ne_zero) B₀)
      (A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) openSquareOpens Dot.{0})
      (T T' : SurfaceDiagram.{0, 0} openSquareOpens A.neg B.neg)
      (R R' : SpecialRibbonGraph 2 A B),
      (forkBoundary X Y 1 one_ne_zero).cylinderDiagram.IsStack (Diagram.fork f hB) S ∧
        T.figure = (Diagram.fork f hB).toSurface.figure ∧ T'.figure = S.toSurface.figure ∧
        R.1 = T.isotopyClass ∧ R'.1 = T'.isotopyClass ∧ T'.figure ≠ T.figure ∧ R = R' := by
  obtain ⟨S, hS⟩ := Diagram.exists_isStack (forkBoundary X Y 1 one_ne_zero).cylinderDiagram
    (Diagram.fork f hB)
  have h := ribbonIsotopic_of_isomorphic (Diagram.isomorphic_of_cylinder_isStack _ _ S
    (Boundary.isVertical_cylinderDiagram _) hS).symm
  have h2 : (Diagram.fork f hB).toSurface.IsSpecial 2 := fun c =>
    (forkGraph_isSpecialCoupon_iff 2 c).2 rfl
  obtain ⟨A, B, T, T', R, R', hT, hT', hR, hR', hne, e⟩ := SurfaceDiagram.exists_neg_pair
    (fun T T' => T'.figure ≠ T.figure) h2
    ((SurfaceDiagram.isSpecial_iff_of_ribbonIsotopic h 2).1 h2)
    (Diagram.figure_toSurface_ne_of_cylinder_isStack _ _ S
      (Boundary.isVertical_cylinderDiagram _) hS rfl)
  exact ⟨S, A, B, T, T', R, R', hS, hT, hT', hR, hR', hne, e.2 h⟩

/-- **The order of contact of a band and a coupon does not matter.** Two coupons are joined by one
band, which makes a special ribbon graph for `N = 1`. When the coupons are moved sideways and bent,
the band no longer continues them smoothly, so no deformation of space carries the one graph to the
other; but ribbon graphs lead from the one to the other, and they are the same special ribbon
graph. -/
theorem specialRibbonGraph_dumbbellSlide {A₀ B₀ : Boundary Dot.{0}} (hA : A₀.pts = ∅)
    (hB : B₀.pts = ∅) (ε : Bool) (col : (dumbbellGraph ε).Colouring Dot.{0}) :
    ∃ (A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) openSquareOpens Dot.{0})
      (T T' : SurfaceDiagram.{0, 0} openSquareOpens A.neg B.neg) (R R' : SpecialRibbonGraph 1 A B),
      T.figure = (Diagram.dumbbell hA hB ε col).toSurface.figure ∧
        T'.figure =
          (Diagram.dumbbellSlide hA hB ε col (1 / 6) (by norm_num)).toSurface.figure ∧
        R.1 = T.isotopyClass ∧ R'.1 = T'.isotopyClass ∧
        ¬ Relation.EqvGen (fun F G => ∃ H, F.IsIsotopy H G) (Diagram.dumbbell hA hB ε col)
          (Diagram.dumbbellSlide hA hB ε col (1 / 6) (by norm_num)) ∧ R = R' :=
  have h := ribbonIsotopic_dumbbellSlide hA hB ε col
  have ⟨A, B, T, T', R, R', hT, hT', hR, hR', _, e⟩ := SurfaceDiagram.exists_neg_pair
    (fun _ _ => True) (T₀ := (Diagram.dumbbell hA hB ε col).toSurface)
    (T₀' := (Diagram.dumbbellSlide hA hB ε col (1 / 6) (by norm_num)).toSurface)
    (dumbbellGraph_isSpecialCoupon ε) (dumbbellGraph_isSpecialCoupon ε) trivial
  ⟨A, B, T, T', R, R', hT, hT', hR, hR', h.2, e.2 h.1⟩

/-- The coupon of a morphism, with one band directed into it and one band directed out of it:
drawn over the open square, it is a diagram of ribbon graphs that are not special for any
number. -/
theorem specialRibbonGraph_elementary {X Y : Dot.{0}} (f : X ⟶ Y) :
    ∃ (A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) openSquareOpens Dot.{0})
      (T : SurfaceDiagram.{0, 0} openSquareOpens A.neg B.neg),
      T.graph = elementaryGraph ∧ T.figure = (Diagram.elementary f).toSurface.figure ∧
        ∀ N, ¬ ∃ R : SpecialRibbonGraph N A B, R.1 = T.isotopyClass :=
  (Diagram.elementary f).toSurface.exists_neg_of_not_isSpecial fun N h =>
    elementaryGraph_not_isSpecialCoupon N 0 (h (0 : Fin 1))

/-- A coupon with one band below it and one band above it, both directed into it: drawn over the
open square, it is a diagram of ribbon graphs that are not special for any number, since the
bands are split between the two bases. -/
theorem specialRibbonGraph_split :
    ∃ (A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) openSquareOpens Dot.{0})
      (T : SurfaceDiagram.{0, 0} openSquareOpens A.neg B.neg),
      T.graph = { elementaryGraph with dir := ![true, false] } ∧
        ∀ N, ¬ ∃ R : SpecialRibbonGraph N A B, R.1 = T.isotopyClass :=
  have ⟨A, B, T, hg, _, h⟩ := Diagram.split.toSurface.exists_neg_of_not_isSpecial fun N h =>
    splitGraph_not_isSpecialCoupon N 0 (h (0 : Fin 1))
  ⟨A, B, T, hg, h⟩

/-- The theta graph, two coupons joined by three bands of directions `ε`: drawn over the open
square, it is a diagram of ribbon graphs that are special exactly for `N = 3` and when the
three bands are directed the same way, out of the one coupon and into the other. -/
theorem specialRibbonGraph_theta_iff {A₀ B₀ : Boundary Dot.{0}} (hA : A₀.pts = ∅)
    (hB : B₀.pts = ∅)
    (ε : Fin 3 → Bool) (col : (thetaGraph ε).Colouring Dot.{0}) :
    ∃ (A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) openSquareOpens Dot.{0})
      (T : SurfaceDiagram.{0, 0} openSquareOpens A.neg B.neg),
      T.graph = thetaGraph ε ∧ T.figure = (Diagram.theta hA hB ε col).toSurface.figure ∧
        ∀ N, (∃ R : SpecialRibbonGraph N A B, R.1 = T.isotopyClass) ↔
          N = 3 ∧ ε 0 = ε 1 ∧ ε 1 = ε 2 :=
  (Diagram.theta hA hB ε col).toSurface.exists_neg_of_isSpecial_iff fun N =>
    thetaGraph_isSpecialCoupon_iff ε N

/-! ### Annuli -/

/-- The framing matters: a round annulus that makes one full turn around its core is another special
ribbon graph than the flat annulus with the same core. -/
theorem specialRibbonGraph_turnedAnnulus (N : ℕ) (X : Dot.{0}) :
    ∃ (A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) openSquareOpens Dot.{0})
      (T T' : SurfaceDiagram.{0, 0} openSquareOpens A.neg B.neg) (R R' : SpecialRibbonGraph N A B),
      T.figure = (Diagram.roundAnnulus X true).toSurface.figure ∧
        T'.figure = (Diagram.turnedAnnulus X).toSurface.figure ∧
        R.1 = T.isotopyClass ∧ R'.1 = T'.isotopyClass ∧ R ≠ R' :=
  have ⟨A, B, T, T', R, R', hT, hT', hR, hR', _, e⟩ := SurfaceDiagram.exists_neg_pair
    (fun _ _ => True) (T₀ := (Diagram.roundAnnulus X true).toSurface)
    (T₀' := (Diagram.turnedAnnulus X).toSurface)
    (SurfaceDiagram.isSpecial_of_coupons_eq_zero rfl N)
    (SurfaceDiagram.isSpecial_of_coupons_eq_zero rfl N) trivial
  ⟨A, B, T, T', R, R', hT, hT', hR, hR', mt e.1 (not_ribbonIsotopic_turnedAnnulus X)⟩

/-! ### Colours -/

/-- A diagram of a special ribbon graph has one colouring only: the colour of the bands and the
label of the coupons carry nothing. -/
theorem SpecialRibbonGraph.colouring_eq (R : SpecialRibbonGraph N A B)
    (T : SurfaceDiagram.{0, 0} U A.neg B.neg) (_h : R.1 = T.isotopyClass)
    (col : T.graph.Colouring Dot.{0}) : col = T.colouring :=
  Colouring.eq_of_dot _ _ _

end RibbonGraphB
