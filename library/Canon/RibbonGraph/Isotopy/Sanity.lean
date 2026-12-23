import Canon.Lemmas.FurtherNotions.CouponTurn
import Canon.Lemmas.FurtherNotions.CouponTurn.SlidCoupon
import Canon.Lemmas.FurtherNotions.RibbonIsotopy.Evaluation
import Canon.Lemmas.FurtherNotions.RibbonIsotopy.Stages
import Canon.Lemmas.RibbonGraph.BraidPaths
import Canon.Lemmas.RibbonGraph.CouponCount
import Canon.Lemmas.RibbonGraph.CouponOrder
import Canon.Lemmas.RibbonGraph.CouponPair
import Canon.Lemmas.RibbonGraph.DumbbellSlide
import Canon.Lemmas.RibbonGraph.Eval.RibbonFunctor
import Canon.Lemmas.RibbonGraph.EvalLaws.PresentedEvaluation
import Canon.Lemmas.RibbonGraph.FigurePoints
import Canon.Lemmas.RibbonGraph.FullTwistTube
import Canon.Lemmas.RibbonGraph.Isotopies
import Canon.Lemmas.RibbonGraph.LegDirection
import Canon.Lemmas.RibbonGraph.LoopFraming
import Canon.Lemmas.RibbonGraph.Stacking
import Canon.Lemmas.RibbonGraph.Surface.Category
import Canon.Lemmas.RibbonGraph.TubeCalculus
import Canon.Lemmas.RibbonGraph.TwistIsomorphic
import Canon.Lemmas.RibbonGraph.ZigzagAlgebra
import Canon.Lemmas.RibbonGraph.ZigzagIsotopy
import Canon.Lemmas.SurgeredRibbon.Translate
import Canon.Models.RibbonTargets
import Canon.Published5.RibbonIsotopy.Sanity
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Tests for isotopy of coloured ribbon diagrams

* A 3-ball is compact and connected.
* The square is one of the surfaces of Definition 1.4 of Cooke: on the diagrams over the open
  square, an open subset of the plane, isotopy of diagrams over a surface is this notion.
* Contact: a ribbon may slide along the bases of its coupons, and it may bend away from a coupon that
  it continued smoothly. Deformations of space alone would not allow this.
* Diagrams with the same figure are isomorphic, so renumbering and reparametrising the ribbons
  of a diagram gives an isomorphic diagram.
* One deformation of space: the one that does not move is an isotopy between two diagrams exactly
  when they are the same ribbon graph; a deformation determines the ribbon graph it leads to, so it
  does not lead both to an annulus and to the same annulus with the framing turned over, or with the
  other direction.
* Attachments: isomorphic diagrams join the same points of the bottom and top to coupons of the
  same colours, so two coupons on one ribbon cannot be exchanged.
* Time: the path of each point is smooth, a deformation that does not change with time moves
  no diagram, and no point outside the open cube moves. A family of maps that is merely
  continuous in the time, or one that does not start at the identity, could undo a full turn
  of the framing, which isomorphism keeps (see Framing).
* A coupon moved inside the cube is isotopic, hence isomorphic, to the coupon in its first
  place.
* Being isomorphic is an equivalence relation; isomorphic diagrams have the same colours of
  ribbons and of coupons, so that a coupon is not isomorphic to the empty diagram, and two
  coupons of different colours are not isomorphic.
* Ribbons: an annulus is not isomorphic to the empty diagram, and isomorphic annuli have the
  same colour; vertical ribbons carried along homotopic paths of blocks form isomorphic
  diagrams; the ribbons twisted by a full turn and then by a full turn in the other sense are
  isomorphic to the vertical ribbons; vertical ribbons beside a coupon are not isomorphic to the
  same ribbons beside nothing.
* A diagram slid along the height is isomorphic to the diagram; the vertical ribbons are units
  of stacking up to isomorphism, and stacks of isomorphic diagrams are isomorphic.
* Isomorphic diagrams have the same ribbons at their coupons, directed the same way; so two
  coupons joined by a ribbon are not isomorphic to the same coupons joined by the reversed
  ribbon.
* Isomorphic diagrams have the same number of coupons; so two coupons are not isomorphic to one
  coupon, even when all three have the same colour.
* Framing: the ribbon twisted by a full turn is not isomorphic to the vertical ribbon, although
  the two have the same points, tangent vectors and colour.
* Zigzags: a cap stacked below a cup beside vertical ribbons, so that the ribbons make a zigzag,
  is isomorphic to the straight ribbons, and such stacks exist over every boundary.
* Crossings: two ribbons that cross twice in the same sense are not isomorphic to two vertical
  ribbons, as soon as the colours are seen by the double braiding of some ribbon category; the
  category of vector spaces graded by `ℤ/3` with a cube root of unity is such a category.
* Coupons: diagrams that differ only in the parameters of their coupons are isomorphic, and a coupon
  may be pushed sideways while its ribbons stay in their places. New parameters fix the corners of a
  coupon, and they are those of the ribbon graphs in a manifold.
* Two diagrams are isomorphic exactly when they can be deformed into each other through ribbon
  diagrams, and the functor of the theorem of Reshetikhin and Turaev takes one value on any two such
  diagrams.
-/

namespace RibbonGraphB

namespace IsotopySanity

open CategoryTheory MonoidalCategory Set FurtherNotions.CouponTurn

open scoped _root_.ContDiff Topology

universe w v u

/-- A 3-ball is compact and connected; so the empty set, the whole space and the union of two
disjoint cubes are no 3-balls. -/
theorem isCompact_isConnected_of_isThreeBall {K : Set (ℝ × ℝ × ℝ)} (h : IsThreeBall K) :
    IsCompact K ∧ _root_.IsConnected K := by
  obtain ⟨e⟩ := h
  have h1 : CompactSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have h2 : ConnectedSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isConnected_iff_connectedSpace.1
      ((convex_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).isConnected
        ⟨0, by simp⟩)
  have h3 : CompactSpace K := e.symm.compactSpace
  have h4 : ConnectedSpace K := e.symm.surjective.connectedSpace e.symm.continuous
  exact ⟨isCompact_iff_compactSpace.2 h3, isConnected_iff_connectedSpace.2 h4⟩

variable {C : Type u} [Category.{v} C]

variable [MonoidalCategory C] [RightRigidCategory C] {A B : Boundary C}

/-- Being isomorphic is an equivalence relation on the diagrams between two boundaries. -/
theorem isomorphic_equivalence : Equivalence (Diagram.Isomorphic (A := A) (B := B)) :=
  Relation.EqvGen.is_equivalence _

/-- Isotopic diagrams are isomorphic. -/
theorem isomorphic_of_isotopic {D D' : Diagram A B} (h : D.IsotopicB D') : D.Isomorphic D' :=
  Relation.EqvGen.rel _ _ h

/-- A deformation of space that is an isotopy from a diagram to another makes them isomorphic. -/
theorem isomorphic_of_isIsotopy {H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {D D' : Diagram A B}
    (h : D.IsIsotopy H D') : D.Isomorphic D' :=
  isomorphic_of_isotopic (.inl ⟨H, h⟩)

/-- Two diagrams with the same figure are isomorphic: a diagram is isomorphic to every diagram
obtained from it by renumbering its ribbons and coupons or by changing the parametrisation of
its ribbons. -/
theorem isomorphic_of_figure_eq {D D' : Diagram A B} (h : D'.figure = D.figure) :
    D.Isomorphic D' :=
  isomorphic_of_isotopic (Diagram.isotopic_of_figure_eq h)

/-- Two diagrams are the same ribbon graph: they have the same ribbons and the same coupons with the
same colours; the coupons may be parametrised in different ways. -/
def SameGraph (D D' : Diagram A B) : Prop :=
  D.figure.1 = D'.figure.1 ∧
    (∀ w ∈ D.figure.2, ∃ w' ∈ D'.figure.2, w.2 = w'.2 ∧ IsSameCoupon w.1 w'.1) ∧
    ∀ w' ∈ D'.figure.2, ∃ w ∈ D.figure.2, w.2 = w'.2 ∧ IsSameCoupon w.1 w'.1

/-- The figures of two diagrams agree without the parameters of their coupons exactly when the two
are the same ribbon graph, in the sense of the ribbon graphs in a manifold. -/
theorem sameGraph_iff {D D' : Diagram A B} :
    SameGraph D D' ↔ forgetParameters D.figure = forgetParameters D'.figure := by
  refine ⟨fun ⟨h1, h2, h3⟩ => forgetParameters_eq_iff.2 ⟨h1, fun w hw => ?_, fun w' hw' => ?_⟩,
    fun h => ?_⟩
  · obtain ⟨w', hw', e, hs⟩ := h2 w hw
    obtain ⟨ρ, hρ, e'⟩ := isSameCoupon_iff.1 hs
    exact ⟨ρ, hρ, by rwa [e, e']⟩
  · obtain ⟨w, hw, e, hs⟩ := h3 w' hw'
    obtain ⟨ρ, hρ, e'⟩ := isSameCoupon_iff.1 hs.symm
    exact ⟨ρ, hρ, by rwa [← e, e']⟩
  · obtain ⟨h1, h2, h3⟩ := forgetParameters_eq_iff.1 h
    refine ⟨h1, fun w hw => ?_, fun w' hw' => ?_⟩
    · obtain ⟨ρ, hρ, hw'⟩ := h2 w hw
      exact ⟨_, hw', rfl, isSameCoupon_iff.2 ⟨ρ, hρ, rfl⟩⟩
    · obtain ⟨ρ, hρ, hw⟩ := h3 w' hw'
      exact ⟨_, hw, rfl, (isSameCoupon_iff.2 ⟨ρ, hρ, rfl⟩).symm⟩

/-- Isomorphism ignores how coupons are parametrised: two diagrams with the same ribbons and the
same coupons are isomorphic. -/
theorem isomorphic_of_sameGraph {D D' : Diagram A B} (h : SameGraph D D') : D.Isomorphic D' :=
  isomorphic_of_isIsotopy (Diagram.isIsotopy_id_of_forgetParameters_eq (sameGraph_iff.1 h).symm)

/-- The deformation that does not move is an isotopy from a diagram to another exactly when the
two are the same ribbon graph; they are then isomorphic. -/
theorem isIsotopy_id_iff {D D' : Diagram A B} :
    D.IsIsotopy (fun _ p => p) D' ↔ SameGraph D D' ∧ D.Isomorphic D' := by
  constructor
  · rintro ⟨-, -, -, -, h⟩
    have h' : SameGraph D D' := sameGraph_iff.2 (h.trans (congrArg _ (Figure.map_id _))).symm
    exact ⟨h', isomorphic_of_sameGraph h'⟩
  · rintro ⟨h, -⟩
    exact Diagram.isIsotopy_id_of_forgetParameters_eq (sameGraph_iff.1 h).symm

/-- An isotopy determines the ribbon graph it leads to: two diagrams reached from one diagram by the
same deformation have the same points with the same tangent directions, framings and colours and
the same coloured coupons, and they are isomorphic. -/
theorem sameGraph_of_isIsotopy {H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {D D' D'' : Diagram A B}
    (h : D.IsIsotopy H D') (h' : D.IsIsotopy H D'') : SameGraph D' D'' ∧ D'.Isomorphic D'' := by
  have e : SameGraph D' D'' := sameGraph_iff.2 (h.2.2.2.2.trans h'.2.2.2.2.symm)
  exact ⟨e, isomorphic_of_sameGraph e⟩

/-- Two diagrams without coupons that are the same ribbon graph have the same figure. -/
theorem figure_eq_of_sameGraph {D D' : Diagram A B} (h : SameGraph D D')
    (h0 : D.graph.coupons = 0) : D.figure = D'.figure :=
  eq_of_forgetParameters_eq (sameGraph_iff.1 h) (Diagram.figure_snd_eq_empty h0)

/-- Framing: a deformation that is an isotopy from a diagram to the annulus framed towards the
viewer is not an isotopy from this diagram to the annulus on the same circle framed away from
the viewer, although the two annuli have the same points, tangent directions and colours. -/
theorem not_isIsotopy_loopBack (hA : A.pts = ∅) (hB : B.pts = ∅) (X : C) (ε : Bool)
    {H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {D : Diagram A B}
    (h : D.IsIsotopy H (Diagram.loop hA hB X ε)) :
    D.Isomorphic (Diagram.loop hA hB X ε) ∧ ¬ D.IsIsotopy H (Diagram.loopBack hA hB X ε) :=
  ⟨isomorphic_of_isIsotopy h, fun h' => Diagram.loopBack_figure_ne hA hB X ε
    (figure_eq_of_sameGraph (sameGraph_of_isIsotopy h' h).1 rfl)⟩

/-- Direction: a deformation that is an isotopy from a diagram to the annulus run through in
one direction is not an isotopy from this diagram to the annulus on the same circle run through
in the other direction, although the two annuli have the same points, framings and colours. -/
theorem not_isIsotopy_loop_of_dir (hA : A.pts = ∅) (hB : B.pts = ∅) (X : C)
    {H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {D : Diagram A B}
    (h : D.IsIsotopy H (Diagram.loop hA hB X true)) :
    D.Isomorphic (Diagram.loop hA hB X true) ∧ ¬ D.IsIsotopy H (Diagram.loop hA hB X false) :=
  ⟨isomorphic_of_isIsotopy h, fun h' => Diagram.loop_figure_ne_of_dir hA hB X
    (figure_eq_of_sameGraph (sameGraph_of_isIsotopy h h').1 rfl)⟩

/-- The colours of the ribbons of a diagram, read off from its figure. -/
theorem image_colour_figure (D : Diagram A B) :
    (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C => z.2.2.2) '' D.figure.1 =
      range D.colouring.ribbon := by
  ext X
  constructor
  · rintro ⟨z, ⟨r, s, -, a, -, b, -, c, rfl⟩, rfl⟩
    exact ⟨r, rfl⟩
  · rintro ⟨r, rfl⟩
    exact ⟨_, ⟨r, 0, by simp, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩

/-- The colours of the coupons of a diagram, read off from its figure. -/
theorem image_snd_figure (D : Diagram A B) :
    Prod.snd '' D.figure.2 = range fun c => Arrow.mk (D.colouring.coupon c) := by
  ext X
  constructor
  · rintro ⟨w, ⟨c, rfl⟩, rfl⟩
    exact ⟨c, rfl⟩
  · rintro ⟨c, rfl⟩
    exact ⟨_, ⟨c, rfl⟩, rfl⟩

/-- Isomorphic diagrams have the same colours of ribbons and the same colours of coupons. -/
theorem colours_eq_of_isomorphic {D D' : Diagram A B} (h : D.Isomorphic D') :
    range D.colouring.ribbon = range D'.colouring.ribbon ∧
      (range fun c => Arrow.mk (D.colouring.coupon c)) =
        range fun c => Arrow.mk (D'.colouring.coupon c) := by
  induction h with
  | rel D D' h =>
    refine Prod.mk.inj (eq_of_isotopicB (f := fun D : Diagram A B => (range D.colouring.ribbon,
      range fun c => Arrow.mk (D.colouring.coupon c))) (fun _ h1 => Prod.ext ?_ ?_)
      (fun _ _ _ => rfl) (fun ⟨_, _, _, _, _, _, _, h0, h1⟩ => congrArg (fun x : Σ Γ : RibbonGraphB,
        Γ.Colouring C × (Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ) × (Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ) ×
          (Fin Γ.coupons → ℝ × ℝ → ℝ × ℝ × ℝ) => (range x.2.1.ribbon,
            range fun c => Arrow.mk (x.2.1.coupon c))) h1.symm) h)
    · simp only [← image_colour_figure, h1]
      simp only [Figure.map, image_image]
    · simp only [← image_snd_figure, h1]
      simp only [Figure.map, image_image]
  | refl D => exact ⟨rfl, rfl⟩
  | symm D D' _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
  | trans D D' D'' _ _ ih ih' => exact ⟨ih.1.trans ih'.1, ih.2.trans ih'.2⟩

/-- A coupon is not isomorphic to the diagram with no ribbon and no coupon. -/
theorem not_isomorphic_void_floating (hA : A.pts = ∅) (hB : B.pts = ∅) (f : 𝟙_ C ⟶ 𝟙_ C) :
    ¬ (Diagram.void hA hB : Diagram A B).Isomorphic (Diagram.floating hA hB f) := by
  intro h
  have h1 := (colours_eq_of_isomorphic h).2
  have h2 : Arrow.mk f ∈ range fun c =>
      Arrow.mk ((Diagram.floating hA hB f : Diagram A B).colouring.coupon c) :=
    ⟨(0 : Fin 1), rfl⟩
  rw [← h1] at h2
  obtain ⟨c, -⟩ := h2
  exact c.elim0

/-- Two coupons without ribbons that are isomorphic have the same colour. -/
theorem eq_of_isomorphic_floating (hA : A.pts = ∅) (hB : B.pts = ∅) (f g : 𝟙_ C ⟶ 𝟙_ C)
    (h : (Diagram.floating hA hB f : Diagram A B).Isomorphic (Diagram.floating hA hB g)) :
    f = g := by
  have h1 := (colours_eq_of_isomorphic h).2
  have h2 : Arrow.mk f ∈ range fun c =>
      Arrow.mk ((Diagram.floating hA hB f : Diagram A B).colouring.coupon c) :=
    ⟨(0 : Fin 1), rfl⟩
  rw [h1] at h2
  obtain ⟨c, hc⟩ := h2
  have h3 : Arrow.mk g = Arrow.mk f := hc
  exact ((Arrow.mk_inj _ _).1 h3).symm

/-- The points of a coupon without ribbons are the points of its rectangle. -/
theorem support_floating (hA : A.pts = ∅) (hB : B.pts = ∅) (f : 𝟙_ C ⟶ 𝟙_ C) :
    (Diagram.floating hA hB f : Diagram A B).support = Diagram.midPlaque '' unitSquare := by
  ext p
  constructor
  · rintro (h | h)
    · obtain ⟨r, -⟩ := mem_iUnion.1 h
      exact r.elim0
    · obtain ⟨c, hc⟩ := mem_iUnion.1 h
      exact hc
  · intro h
    exact Or.inr (mem_iUnion.2 ⟨(0 : Fin 1), h⟩)

/-- A deformation of space pushes a coupon towards the viewer inside the cube, by at most `1 / 10`: it
translates a neighbourhood of the coupon and is cut off by a smooth function which vanishes near the
faces of the cube. -/
theorem exists_isIsotopy_floating_floatingAt (hA : A.pts = ∅) (hB : B.pts = ∅) (f : 𝟙_ C ⟶ 𝟙_ C)
    (a : ℝ) (ha : a ∈ Icc (0 : ℝ) (1 / 10))
    (ho : ((1 / 2 + a, 1 / 4, 1 / 3) : ℝ × ℝ × ℝ) ∈ openCube)
    (ho' : ((1 / 2 + a, 1 / 4 + 1 / 2, 1 / 3 + 1 / 3) : ℝ × ℝ × ℝ) ∈ openCube) :
    ∃ H, (Diagram.floating hA hB f : Diagram A B).IsIsotopy H
      (Diagram.floatingAt hA hB (1 / 2 + a, 1 / 4, 1 / 3) ho ho' f) := by
  let c : ℝ × ℝ × ℝ := (1 / 2, 1 / 2, 1 / 2)
  let φ : ContDiffBump c := ⟨3 / 10, 2 / 5, by norm_num, by norm_num⟩
  let d : ℝ × ℝ × ℝ := (a, 0, 0)
  have hφ1 : ∀ q ∈ unitSquare, φ (Diagram.midPlaque q) = 1 := by
    intro q hq
    apply φ.one_of_mem_closedBall
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hq
    rw [Metric.mem_closedBall, Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq,
      Real.dist_eq]
    simp only [Diagram.midPlaque_apply, c]
    refine max_le ?_ (max_le ?_ ?_)
    · rw [abs_le]
      constructor <;> norm_num
    · rw [abs_le]
      constructor <;> linarith
    · rw [abs_le]
      constructor <;> linarith
  have key : ∀ t : ℝ, (fun p : ℝ × ℝ × ℝ => p + (t * φ p) • d) ∘
      unitSquare.domRestrict Diagram.midPlaque =
        unitSquare.domRestrict (flatPlaque (1 / 2 + t * a, 1 / 4, 1 / 3) (1 / 2) (1 / 3)) := by
    intro t
    funext ⟨q, hq⟩
    show Diagram.midPlaque q + (t * φ (Diagram.midPlaque q)) • d = _
    rw [hφ1 q hq, mul_one]
    simp [Diagram.midPlaque_apply, flatPlaque, d]
  have hcube : ∀ t ∈ Icc (0 : ℝ) 1,
      ((1 / 2 + t * a, 1 / 4, 1 / 3) : ℝ × ℝ × ℝ) ∈ openCube ∧
        ((1 / 2 + t * a, 1 / 4 + 1 / 2, 1 / 3 + 1 / 3) : ℝ × ℝ × ℝ) ∈ openCube := by
    intro t ht
    have h1 : 0 ≤ t * a := mul_nonneg ht.1 ha.1
    have h2 : t * a ≤ 1 / 10 := by nlinarith [ht.1, ht.2, ha.1, ha.2]
    simp only [openCube, openSquare, mem_ofPred_eq, mem_prod, mem_Ioo]
    refine ⟨⟨⟨⟨by linarith, by linarith⟩, by norm_num, by norm_num⟩, by norm_num, by norm_num⟩,
      ⟨⟨by linarith, by linarith⟩, by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
  refine ⟨fun t p => p + (t * φ p) • d, ?_, ?_, ⟨Metric.closedBall c (2 / 5), ?_, ?_, ?_⟩, ?_,
    congrArg _ ?_⟩
  · exact contDiff_snd.add
      ((contDiff_fst.mul (φ.contDiff.comp contDiff_snd)).smul contDiff_const)
  · intro p
    simp
  · refine isThreeBall_of_convex (convex_closedBall c _) (isCompact_closedBall c _) ?_
    rw [interior_closedBall c (by norm_num)]
    exact ⟨c, Metric.mem_ball_self (by norm_num)⟩
  · intro p hp
    rw [Metric.mem_closedBall, Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq,
      Real.dist_eq] at hp
    simp only [max_le_iff, abs_le, c] at hp
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩ := hp
    simp only [mem_Icc, Prod.le_def, Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one]
    refine ⟨⟨by linarith, by linarith, by linarith⟩, by linarith, by linarith, by linarith⟩
  · intro t p hp
    rw [interior_closedBall c (by norm_num)] at hp
    have h0 : φ p = 0 := φ.zero_of_le_dist (by simpa [Metric.mem_ball] using hp)
    simp [h0]
  · intro t ht
    constructor
    · intro p hp p' hp' hpp'
      rw [support_floating] at hp hp'
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨q', hq', rfl⟩ := hp'
      simp only [hφ1 q hq, hφ1 q' hq', mul_one] at hpp'
      exact add_right_cancel hpp'
    · refine ⟨Diagram.floatingAt hA hB (1 / 2 + t * a, 1 / 4, 1 / 3) (hcube t ht).1
        (hcube t ht).2 f, ?_⟩
      rw [Diagram.floatingAt_figure, Diagram.floating_figure]
      simp only [Figure.map, image_empty, image_singleton, key t]
  · have k1 := key 1
    simp only [one_mul] at k1
    rw [Diagram.floatingAt_figure, Diagram.floating_figure]
    simp only [Figure.map, image_empty, image_singleton, one_mul, k1]

/-- A coupon pushed towards the viewer inside the cube, by at most `1 / 10`, is isotopic to the
coupon in its first place. -/
theorem isotopic_floating_floatingAt (hA : A.pts = ∅) (hB : B.pts = ∅) (f : 𝟙_ C ⟶ 𝟙_ C) (a : ℝ)
    (ha : a ∈ Icc (0 : ℝ) (1 / 10)) (ho : ((1 / 2 + a, 1 / 4, 1 / 3) : ℝ × ℝ × ℝ) ∈ openCube)
    (ho' : ((1 / 2 + a, 1 / 4 + 1 / 2, 1 / 3 + 1 / 3) : ℝ × ℝ × ℝ) ∈ openCube) :
    (Diagram.floating hA hB f : Diagram A B).IsotopicB
      (Diagram.floatingAt hA hB (1 / 2 + a, 1 / 4, 1 / 3) ho ho' f) :=
  .inl (exists_isIsotopy_floating_floatingAt hA hB f a ha ho ho')

/-- A coupon pushed towards the viewer inside the cube, by at most `1 / 10`, is isomorphic to
the coupon in its first place. -/
theorem isomorphic_floating_floatingAt (hA : A.pts = ∅) (hB : B.pts = ∅) (f : 𝟙_ C ⟶ 𝟙_ C)
    (a : ℝ) (ha : a ∈ Icc (0 : ℝ) (1 / 10))
    (ho : ((1 / 2 + a, 1 / 4, 1 / 3) : ℝ × ℝ × ℝ) ∈ openCube)
    (ho' : ((1 / 2 + a, 1 / 4 + 1 / 2, 1 / 3 + 1 / 3) : ℝ × ℝ × ℝ) ∈ openCube) :
    (Diagram.floating hA hB f : Diagram A B).Isomorphic
      (Diagram.floatingAt hA hB (1 / 2 + a, 1 / 4, 1 / 3) ho ho' f) :=
  isomorphic_of_isotopic (isotopic_floating_floatingAt hA hB f a ha ho ho')

/-- An annulus is not isomorphic to the diagram with no ribbon and no coupon. -/
theorem not_isomorphic_void_loop (hA : A.pts = ∅) (hB : B.pts = ∅) (X : C) (ε : Bool) :
    ¬ (Diagram.void hA hB : Diagram A B).Isomorphic (Diagram.loop hA hB X ε) := by
  intro h
  have h1 := (colours_eq_of_isomorphic h).1
  have h2 : X ∈ range (Diagram.loop hA hB X ε : Diagram A B).colouring.ribbon :=
    ⟨(0 : Fin 1), rfl⟩
  rw [← h1] at h2
  obtain ⟨r, -⟩ := h2
  exact r.elim0

/-- Two annuli that are isomorphic have the same colour, whatever their directions. -/
theorem eq_of_isomorphic_loop (hA : A.pts = ∅) (hB : B.pts = ∅) (X Y : C) (ε ε' : Bool)
    (h : (Diagram.loop hA hB X ε : Diagram A B).Isomorphic (Diagram.loop hA hB Y ε')) :
    X = Y := by
  have h1 := (colours_eq_of_isomorphic h).1
  have h2 : X ∈ range (Diagram.loop hA hB X ε : Diagram A B).colouring.ribbon :=
    ⟨(0 : Fin 1), rfl⟩
  rw [h1] at h2
  obtain ⟨r, hr⟩ := h2
  exact hr.symm

/-- Ribbons carried along homotopic paths: if two paths of one block are homotopic, the vertical
ribbons over an object carried along the first path and along the second form isomorphic
diagrams. -/
theorem isomorphic_of_homotopic_tubeFigure {A X Y : Boundary C} {P P' : ℝ → Block}
    (hP : Block.IsPath fun t (_ : Fin 1) => P t)
    (h : Block.Homotopic (fun t (_ : Fin 1) => P t) fun t _ => P' t)
    (hX : X.pts = Boundary.movePt (P 0) '' A.pts) (hY : Y.pts = Boundary.movePt (P 1) '' A.pts)
    {E E' : Diagram X Y} (hE : E.figure = A.tubeFigure P) (hE' : E'.figure = A.tubeFigure P') :
    E.Isomorphic E' := by
  obtain ⟨E₀, hE₀⟩ := exists_diagram_cylinder A
  refine isomorphic_tubes (D := fun _ : Fin 1 => E₀) (D' := fun _ => E₀)
    (fun _ => Relation.EqvGen.refl _) hP h ?_ ?_ ?_ ?_
  · simpa only [iUnion_const] using hX
  · simpa only [iUnion_const] using hY
  · rw [iSup_const, hE₀]
    exact hE
  · rw [iSup_const, hE₀]
    exact hE'

/-- The vertical ribbons over an object twisted by a full turn, stacked with the same ribbons
twisted by a full turn in the other sense, form a diagram isomorphic to the vertical ribbons. -/
theorem isomorphic_stack_fullTurn_rev {A : Boundary C} {T T' S E : Diagram A A}
    (hT : T.figure = A.tubeFigure Block.fullTurn)
    (hT' : T'.figure = A.tubeFigure fun t => Block.fullTurn (1 - t)) (hS : T.IsStack T' S)
    (hE : E.IsVertical) : S.Isomorphic E := by
  obtain ⟨E₀, hE₀⟩ := exists_diagram_cylinder A
  obtain ⟨S₀, hS₀⟩ := E₀.exists_isStack E₀
  have hpts : A.pts = ⋃ _ : Fin 1, Boundary.movePt Block.one '' A.pts := by
    simp only [iUnion_const]
    rw [image_congr fun a _ => Boundary.movePt_one a, image_id']
  have hP := Block.isPath_fullTurn
  have hPQ : (fun t (_ : Fin 1) => Block.fullTurn t) 1 =
      Block.rev (fun t (_ : Fin 1) => Block.fullTurn t) 0 :=
    (Block.rev_zero fun t (_ : Fin 1) => Block.fullTurn t).symm
  have h₁ : T.figure = ⨆ _ : Fin 1, E₀.figure.map (Block.tube fun t => Block.fullTurn t) := by
    rw [hT, iSup_const, hE₀]
    rfl
  have h₂ : T'.figure =
      ⨆ _ : Fin 1, E₀.figure.map (Block.tube fun t => Block.fullTurn (1 - t)) := by
    rw [hT', iSup_const, hE₀]
    rfl
  have hfig : S.figure = ⨆ j : Fin 1, S₀.figure.map (Block.tube fun t =>
      Block.concat (fun t (_ : Fin 1) => Block.fullTurn t)
        (Block.rev fun t (_ : Fin 1) => Block.fullTurn t) t j) :=
    Diagram.IsStack.figure_tubes (D := fun _ => E₀) (D' := fun _ => E₀) (S := fun _ => S₀)
      (fun _ => hS₀) hP hP.rev hPQ h₁ h₂ hS
  refine isomorphic_tubes (D := fun _ : Fin 1 => S₀) (D' := fun _ => E₀)
    (fun _ => Diagram.isomorphic_of_isStack_cylinder E₀ E₀ S₀ hE₀ hS₀)
    (hP.concat hP.rev hPQ) Block.fullTurn_concat_rev_homotopic ?_ ?_ hfig ?_
  · rw [Block.concat_zero _ hP.rev]
    simpa only [Block.fullTurn_zero] using hpts
  · rw [Block.concat_one hP hPQ, Block.rev_one]
    simpa only [Block.fullTurn_zero] using hpts
  · rw [iSup_const, Block.tube_one, Figure.map_id, hE₀]
    exact hE

/-- Vertical ribbons with a coupon beside them are not isomorphic to the same ribbons with
nothing beside them. -/
theorem not_isomorphic_isTensor_void_floating {A A' : Boundary C} (hA' : A'.pts = ∅)
    (f : 𝟙_ C ⟶ 𝟙_ C) {E : Diagram A A} (hE : E.IsVertical)
    {H H' : Diagram (A.tensor A') (A.tensor A')} (h : E.IsTensor (Diagram.void hA' hA') H)
    (h' : E.IsTensor (Diagram.floating hA' hA' f) H') : ¬ H.Isomorphic H' := by
  intro hiso
  have h1 := (colours_eq_of_isomorphic hiso).2
  rw [← image_snd_figure, ← image_snd_figure] at h1
  have hE' : E.figure = A.cylinder := hE
  have e : H.figure.2 = ∅ := by
    have := congrArg Prod.snd h
    rw [this, hE', Diagram.void_figure]
    simp [Figure.map, Boundary.cylinder]
  have e' : (unitSquare.domRestrict (Block.tube (fun _ => Block.rHalf) ∘ Diagram.midPlaque),
      Arrow.mk f) ∈ H'.figure.2 := by
    have := congrArg Prod.snd h'
    rw [this, hE', Diagram.floating_figure]
    right
    exact ⟨_, rfl, rfl⟩
  have h2 : Arrow.mk f ∈ Prod.snd '' H'.figure.2 := ⟨_, e', rfl⟩
  rw [← h1, e] at h2
  simp at h2

/-! ### Sliding along the height, the units of stacking, and the directions of ribbons -/

/-- Sliding a diagram along the height is an isotopy: for a smooth change of heights `h` with
positive derivative that is the identity near the heights `0` and `1`, there is a diagram whose
ribbons and coupons are those of `D` moved by `(x, y, t) ↦ (x, y, h t)`, with tangent and framing
vectors moved by the derivative, and it is isomorphic to `D`. -/
theorem exists_isomorphic_map_height (D : Diagram A B) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hd : ∀ z, 0 < deriv h z) (hn0 : ∀ᶠ z in 𝓝 0, h z = z) (hn1 : ∀ᶠ z in 𝓝 1, h z = z) :
    ∃ D' : Diagram A B, D'.figure = D.figure.map (fun p => (p.1, p.2.1, h p.2.2)) ∧
      D.Isomorphic D' :=
  ⟨D.mapHeight hh hd hn0.self_of_nhds hn1.self_of_nhds, D.figure_mapHeight hh hd _ _,
    isomorphic_of_isotopic
      (Diagram.isotopic_of_map_height hh hd hn0 hn1 (D.figure_mapHeight hh hd _ _))⟩

/-- The vertical ribbons are units of stacking up to isomorphism: a diagram stacked on the
vertical ribbons over its bottom, or under the vertical ribbons over its top, is isomorphic to
the diagram itself. -/
theorem isomorphic_of_isStack_isVertical (F : Diagram A B) (E : Diagram A A) (E' : Diagram B B)
    (S S' : Diagram A B) (hE : E.IsVertical) (hE' : E'.IsVertical) (h : E.IsStack F S)
    (h' : F.IsStack E' S') : S.Isomorphic F ∧ S'.Isomorphic F :=
  ⟨Diagram.isomorphic_of_cylinder_isStack E F S hE h,
    Diagram.isomorphic_of_isStack_cylinder F E' S' hE' h'⟩

/-- Stacks of isomorphic diagrams are isomorphic. -/
theorem isomorphic_of_isStack {D₀ : Boundary C} {F F' : Diagram A B} {G G' : Diagram B D₀}
    {S S' : Diagram A D₀} (hF : F.Isomorphic F') (hG : G.Isomorphic G') (h : F.IsStack G S)
    (h' : F'.IsStack G' S') : S.Isomorphic S' := by
  obtain ⟨T, hT⟩ := F'.exists_isStack G
  exact Relation.EqvGen.trans _ _ _ (hF.stack_left h hT) (hG.stack_right hT h')

/-- Isomorphic diagrams have the same ribbons at their coupons, directed the same way: for every
ribbon attached to a base of a coupon of the one, the other has a coupon of the same colour with
a ribbon attached to the same base, top or bottom, that is directed upwards there exactly when
the first one is. -/
theorem exists_leg_of_isomorphic {D D' : Diagram A B} (h : D.Isomorphic D')
    {c : Fin D.graph.coupons} {top : Bool} {b : Fin D.graph.ribbons × Bool}
    (hb : b ∈ D.graph.legs c top) :
    ∃ (c' : Fin D'.graph.coupons) (b' : Fin D'.graph.ribbons × Bool),
      b' ∈ D'.graph.legs c' top ∧
        Arrow.mk (D'.colouring.coupon c') = Arrow.mk (D.colouring.coupon c) ∧
        D'.graph.upward b' (!top) = D.graph.upward b (!top) := by
  have h1 : (Arrow.mk (D.colouring.coupon c), top, D.graph.upward b (!top)) ∈
      D.legDirections := ⟨c, top, b, hb, rfl⟩
  rw [h.legDirections_eq] at h1
  obtain ⟨c', top', b', hb', heq⟩ := h1
  simp only [Prod.mk.injEq] at heq
  obtain ⟨h2, rfl, h3⟩ := heq
  exact ⟨c', b', hb', h2.symm, h3.symm⟩

/-- Reversing a ribbon changes the diagram: two coupons joined by a ribbon directed upwards are
not isomorphic to the same two coupons joined by the same ribbon directed downwards, whatever
the colours. Over the category with one object and one morphism the two diagrams have the same
points, the same framing and the same coloured coupons, and differ only in the direction of the
ribbon. -/
theorem not_isomorphic_dumbbell_reverse (hA : A.pts = ∅) (hB : B.pts = ∅)
    (col : (dumbbellGraph true).Colouring C) (col' : (dumbbellGraph false).Colouring C) :
    ¬ (Diagram.dumbbell hA hB true col : Diagram A B).Isomorphic
      (Diagram.dumbbell hA hB false col') := by
  intro h
  obtain ⟨c', b', hb', -, h3⟩ := exists_leg_of_isomorphic h (c := (0 : Fin 2)) (top := true)
    (b := ((0 : Fin 1), false)) (List.mem_singleton_self _)
  have h4 : (dumbbellGraph false).upward b' (!true) = false := dumbbellGraph_upward false hb'
  have h5 : (dumbbellGraph true).upward ((0 : Fin 1), false) (!true) = true := rfl
  have h6 : false = true := h4.symm.trans (h3.trans h5)
  exact absurd h6 (by simp)

/-- Attachments: isomorphic diagrams join the same points of the bottom and top, along ribbons,
to coupons of the same colours. -/
theorem isJoined_iff_of_isomorphic {D D' : Diagram A B} (h : D.Isomorphic D') (top : Bool)
    {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} (ha : a ∈ (if top then B else A).pts) (φ : Arrow C) :
    D.figure.IsJoined (a.1.1, a.1.2, level top) φ ↔
      D'.figure.IsJoined (a.1.1, a.1.2, level top) φ :=
  h.isJoined_iff top ha φ

/-- Two coupons on one ribbon cannot be exchanged: for two different endomorphisms `f` and `g`
of an object, the diagram with the coupon of `f` below the coupon of `g` on a vertical ribbon is
not isomorphic to the diagram with the coupon of `g` below the coupon of `f`, although the two
have the same colours of ribbons and of coupons. -/
theorem not_isomorphic_of_isStack_elementary {X : C} {f g : X ⟶ X} (hfg : f ≠ g)
    {H H' : Diagram (Boundary.single (1 / 2, 1 / 2) half_mem_openSquare (1, 0) (by simp) X true)
      (Boundary.single (1 / 2, 1 / 2) half_mem_openSquare (1, 0) (by simp) X true)}
    (h : (Diagram.elementary f).IsStack (Diagram.elementary g) H)
    (h' : (Diagram.elementary g).IsStack (Diagram.elementary f) H') : ¬ H.Isomorphic H' :=
  Diagram.not_isomorphic_of_isStack_elementary hfg h h'

/-! ### The number of coupons -/

/-- Isomorphic diagrams have the same number of coupons: the maps of an isotopy are injective on
the points of the diagram, so they never carry two coupons onto one. -/
theorem coupons_eq_of_isomorphic {D D' : Diagram A B} (h : D.Isomorphic D') :
    D.graph.coupons = D'.graph.coupons :=
  h.coupons_eq

/-- Two coupons without ribbons in two parallel planes are not isomorphic to one coupon without
ribbons, whatever the colours, even when the three colours are the same. -/
theorem not_isomorphic_couponPair_floatingRect (hA : A.pts = ∅) (hB : B.pts = ∅) (x₀ x₁ : ℝ)
    (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) (hx₁ : x₁ ∈ Ioo (0 : ℝ) 1) (hne : x₀ ≠ x₁)
    (f₀ f₁ f : 𝟙_ C ⟶ 𝟙_ C) (o : ℝ × ℝ × ℝ) (w h : ℝ) (hw : 0 < w) (hh : 0 < h)
    (ho : o ∈ openCube) (ho' : (o.1, o.2.1 + w, o.2.2 + h) ∈ openCube) :
    ¬ (Diagram.couponPair hA hB x₀ x₁ hx₀ hx₁ hne f₀ f₁ : Diagram A B).Isomorphic
      (Diagram.floatingRect hA hB o w h hw hh ho ho' f) := by
  intro hiso
  have h2 : (2 : ℕ) = 1 := coupons_eq_of_isomorphic hiso
  exact absurd h2 (by decide)

/-! ### Framing: a full turn cannot be undone -/

/-- Framing: over the object with one point at the centre of the square, framed by the first
coordinate direction, a diagram with the figure of the full turn, the figure that defines the
twist of this object, is not isomorphic to a diagram of vertical ribbons, whatever the colour
and the direction of the point. -/
theorem not_isomorphic_fullTurn {X : C} {d : Bool} {A : Boundary C}
    (hA : A.pts = {((1 / 2, 1 / 2), (1, 0), X, d)}) {T E : Diagram A A}
    (hT : T.figure = A.tubeFigure Block.fullTurn) (hE : E.IsVertical) : ¬ T.Isomorphic E :=
  Twist.not_isomorphic_of_figure_eq_tubeFigure_fullTurn hA hT hE

/-- The same on explicit diagrams: the vertical ribbon over the centre of the square whose
framing vector makes one full turn about the ribbon is not isomorphic to the vertical ribbon
with constant framing, although the two have the same points, the same tangent vectors and the
same colour. -/
theorem not_isomorphic_fullTwist_vertical (X : C) (ε : Bool) :
    ¬ (Diagram.fullTwist X ε).Isomorphic
      (Diagram.vertical (1 / 2, 1 / 2) half_mem_openSquare (1, 0) (by simp) X ε) :=
  not_isomorphic_fullTurn rfl (Diagram.fullTwist_figure X ε)
    (Diagram.vertical_isVertical _ _ _ _ _ _)

/-! ### Zigzags -/

/-- A zigzag straightens. Let `T₁` consist of arcs over `P` with both ends on the top beside
vertical ribbons over `P`, and `T₂` of vertical ribbons over `P` beside arcs over `P` with both
ends on the bottom, so that each ribbon of a stack of `T₁` below `T₂` goes up, down and up again.
Every such stack is isomorphic to the ribbons that go straight from the third strip to the
first. -/
theorem isomorphic_zigzag (P : Boundary C) {c c' : ℝ} (hc : P.IsPush c) (hc' : P.IsPush c')
    {X₃ W X₁ : Boundary C} {T₁ : Diagram X₃ W} {T₂ : Diagram W X₁} {H S : Diagram X₃ X₁}
    (hH : T₁.IsStack T₂ H)
    (h₁ : T₁.figure = (P.arcsFigure true c).map (Block.tube fun _ => Block.lTwoThirds) ⊔
      P.cylinder.map (Block.tube fun _ => Block.rThird))
    (h₂ : T₂.figure = P.cylinder.map (Block.tube fun _ => Block.lThird) ⊔
      (P.arcsFigure false c').map (Block.tube fun _ => Block.rTwoThirds))
    (hS : S.figure = P.tubeFigure (Block.slide Block.rThird Block.lThird)) :
    H.Isomorphic S :=
  Diagram.isomorphic_zigzag P hc hc' hH h₁ h₂ hS

open Block in
/-- Over every boundary, with any number of points of any colours and directions, there are a
zigzag and a diagram of straight ribbons, and the two are isomorphic. -/
theorem exists_isomorphic_zigzag (P : Boundary C) :
    ∃ (c : ℝ) (X₃ W X₁ : Boundary C) (T₁ : Diagram X₃ W) (T₂ : Diagram W X₁)
      (H S : Diagram X₃ X₁), P.IsPush c ∧
      T₁.figure = (P.arcsFigure true c).map (tube fun _ => lTwoThirds) ⊔
        P.cylinder.map (tube fun _ => rThird) ∧
      T₂.figure = P.cylinder.map (tube fun _ => lThird) ⊔
        (P.arcsFigure false c).map (tube fun _ => rTwoThirds) ∧
      S.figure = P.tubeFigure (slide rThird lThird) ∧ T₁.IsStack T₂ H ∧ H.Isomorphic S := by
  obtain ⟨c, hc⟩ := P.exists_isPush
  obtain ⟨E, hE⟩ := exists_diagram_arcs true P hc Boundary.empty (P.tensor P.dual) rfl rfl
  obtain ⟨F, hF⟩ := exists_diagram_arcs false P hc (P.dual.tensor P) Boundary.empty rfl rfl
  obtain ⟨V, hV⟩ := P.exists_isVertical
  obtain ⟨X₃, hX₃⟩ : ∃ X : Boundary C, X.pts = ⋃ _ : Fin 1, Boundary.movePt rThird '' P.pts := by
    obtain ⟨X, hX⟩ := Boundary.exists_pts_eq_biUnion_movePt (fun _ : Fin 1 => P)
      (isStrip_single isRect_rThird).isConfig Finset.univ
    exact ⟨X, by simpa [iUnion_const] using hX⟩
  obtain ⟨X₁, hX₁⟩ : ∃ X : Boundary C, X.pts = ⋃ _ : Fin 1, Boundary.movePt lThird '' P.pts := by
    obtain ⟨X, hX⟩ := Boundary.exists_pts_eq_biUnion_movePt (fun _ : Fin 1 => P)
      (isStrip_single isRect_lThird).isConfig Finset.univ
    exact ⟨X, by simpa [iUnion_const] using hX⟩
  obtain ⟨W, hW⟩ : ∃ X : Boundary C, X.pts = ⋃ j : Fin 3,
      Boundary.movePt (![lThird, mThird, rThird] j) '' (![P, P.dual, P] j).pts := by
    obtain ⟨X, hX⟩ := Boundary.exists_pts_eq_biUnion_movePt ![P, P.dual, P]
      isStrip_thirds.isConfig Finset.univ
    exact ⟨X, by simpa using hX⟩
  have hX₃' : X₃.pts = ⋃ j : Fin 2,
      Boundary.movePt (![lTwoThirds, rThird] j) '' (![Boundary.empty, P] j).pts := by
    rw [hX₃, ← iSup_eq_iUnion, ← iSup_eq_iUnion, iSup_fin_two, iSup_const]
    simp [Boundary.empty]
  have hX₁' : X₁.pts = ⋃ j : Fin 2,
      Boundary.movePt (![lThird, rTwoThirds] j) '' (![P, Boundary.empty] j).pts := by
    rw [hX₁, ← iSup_eq_iUnion, ← iSup_eq_iUnion, iSup_fin_two, iSup_const]
    simp [Boundary.empty]
  have hW₁ : W.pts = ⋃ j : Fin 2,
      Boundary.movePt (![lTwoThirds, rThird] j) '' (![P.tensor P.dual, P] j).pts := by
    rw [hW, ← iSup_eq_iUnion, ← iSup_eq_iUnion, iSup_fin_three, iSup_fin_two]
    show Boundary.movePt lThird '' P.pts ∪ Boundary.movePt mThird '' P.dual.pts ∪
        Boundary.movePt rThird '' P.pts =
      Boundary.movePt lTwoThirds '' (Boundary.movePt lHalf '' P.pts ∪
        Boundary.movePt rHalf '' P.dual.pts) ∪ Boundary.movePt rThird '' P.pts
    rw [image_union, ← Boundary.image_movePt_comp, ← Boundary.image_movePt_comp,
      lTwoThirds_comp_lHalf, lTwoThirds_comp_rHalf]
  have hW₂ : W.pts = ⋃ j : Fin 2,
      Boundary.movePt (![lThird, rTwoThirds] j) '' (![P, P.dual.tensor P] j).pts := by
    rw [hW, ← iSup_eq_iUnion, ← iSup_eq_iUnion, iSup_fin_three, iSup_fin_two]
    show Boundary.movePt lThird '' P.pts ∪ Boundary.movePt mThird '' P.dual.pts ∪
        Boundary.movePt rThird '' P.pts =
      Boundary.movePt lThird '' P.pts ∪ Boundary.movePt rTwoThirds ''
        (Boundary.movePt lHalf '' P.dual.pts ∪ Boundary.movePt rHalf '' P.pts)
    rw [image_union, ← Boundary.image_movePt_comp, ← Boundary.image_movePt_comp,
      rTwoThirds_comp_lHalf, rTwoThirds_comp_rHalf, union_assoc]
  obtain ⟨T₁, hT₁⟩ := exists_diagram_tubes (Diagram.pair E V)
    (isPath_const isStrip_lTwoThirds_rThird.isConfig) X₃ W hX₃' hW₁
  obtain ⟨T₂, hT₂⟩ := exists_diagram_tubes (Diagram.pair V F)
    (isPath_const isStrip_lThird_rTwoThirds.isConfig) W X₁ hW₂ hX₁'
  obtain ⟨S, hS⟩ := RibbonCat.exists_diagram_slide (A := fun _ : Fin 1 => P)
    (isStrip_single isRect_rThird) (isStrip_single isRect_lThird) hX₃ hX₁
  obtain ⟨H, hH⟩ := T₁.exists_isStack T₂
  have hVfig : V.figure = P.cylinder := hV
  have h₁ : T₁.figure = (P.arcsFigure true c).map (tube fun _ => lTwoThirds) ⊔
      P.cylinder.map (tube fun _ => rThird) := by
    rw [hT₁, iSup_fin_two, ← hVfig, ← hE]
    rfl
  have h₂ : T₂.figure = P.cylinder.map (tube fun _ => lThird) ⊔
      (P.arcsFigure false c).map (tube fun _ => rTwoThirds) := by
    rw [hT₂, iSup_fin_two, ← hVfig, ← hF]
    rfl
  have hS' : S.figure = P.tubeFigure (slide rThird lThird) := hS.trans iSup_const
  exact ⟨c, X₃, W, X₁, T₁, T₂, H, S, hc, h₁, h₂, hS', hH,
    isomorphic_zigzag P hc hc hH h₁ h₂ hS'⟩

/-- Deformations of space are not progressive: they create and cancel turns in height. For every
colour and direction one of them leads from a diagram with one point at each height to a diagram with
a zigzag ribbon that passes one height more than once. -/
theorem exists_isIsotopy_not_injOn_height (X : C) (d : Bool) :
    ∃ (A B : Boundary C) (D D' : Diagram A B), (∃ H, D.IsIsotopy H D') ∧
      InjOn (fun p : ℝ × ℝ × ℝ => p.2.2) D.support ∧
      ¬ InjOn (fun p : ℝ × ℝ × ℝ => p.2.2) D'.support := by
  let P : Boundary C := Boundary.single (1 / 2, 1 / 2) half_mem_openSquare (1, 0) (by simp) X d
  obtain ⟨c, hc⟩ := P.exists_isPush
  obtain ⟨X₃, hX₃⟩ := Boundary.exists_pts_eq_biUnion_movePt (fun _ : Fin 1 => P)
    (Block.isStrip_single Block.isRect_rThird).isConfig Finset.univ
  obtain ⟨X₁, hX₁⟩ := Boundary.exists_pts_eq_biUnion_movePt (fun _ : Fin 1 => P)
    (Block.isStrip_single Block.isRect_lThird).isConfig Finset.univ
  obtain ⟨S, hS⟩ := RibbonCat.exists_diagram_slide (A := fun _ : Fin 1 => P)
    (Block.isStrip_single Block.isRect_rThird) (Block.isStrip_single Block.isRect_lThird)
    (X := X₃) (Y := X₁) (by simpa [iUnion_const] using hX₃) (by simpa [iUnion_const] using hX₁)
  rw [iSup_const] at hS
  obtain ⟨D', hD', hiso⟩ := Diagram.exists_isotopic_zigStrand false P hc hc S
    (fun a => outward a.2.2.2) (fun a => outward_ne_zero _)
    (hS.trans (Boundary.tubeFigure_slide_rThird_lThird P c c))
  refine ⟨X₃, X₁, S, D', hiso, ?_, ?_⟩
  · have key : ∀ p ∈ S.support, p = ((((Block.slide Block.rThird Block.lThird p.2.2).app
        (1 / 2, 1 / 2)).1), (((Block.slide Block.rThird Block.lThird p.2.2).app
        (1 / 2, 1 / 2)).2), p.2.2) := by
      intro p hp
      rcases S.mem_support_iff_figure.1 hp with ⟨z, hz, rfl⟩ | ⟨w, hw, -⟩
      · have hmem : (z.1, z.2.2.2) ∈ Figure.points S.figure := ⟨z, hz, rfl⟩
        rw [hS, Boundary.points_tubeFigure] at hmem
        obtain ⟨a, ha, t, -, e⟩ := hmem
        have ha' : a = ((1 / 2, 1 / 2), (1, 0), X, d) := ha
        subst ha'
        have e1 := congrArg Prod.fst e
        simp only at e1
        rw [e1]
      · rw [hS] at hw
        simp [Boundary.tubeFigure, Figure.map, Boundary.cylinder] at hw
    intro p hp q hq h
    simp only at h
    rw [key p hp, key q hq, h]
  · intro hinj
    have hmem : ∀ r ∈ Icc (0 : ℝ) 1, zigStrand false c c (1 / 2, 1 / 2) r ∈ D'.support := by
      intro r hr
      refine D'.mem_support_iff_figure.2 (Or.inl ⟨(zigStrand false c c (1 / 2, 1 / 2) r,
        ((1 : ℝ) * outward d) • deriv (zigStrand false c c (1 / 2, 1 / 2)) r,
        (1 : ℝ) • zigFrame (1, 0) r + (0 : ℝ) • deriv (zigStrand false c c (1 / 2, 1 / 2)) r, X),
        ?_, rfl⟩)
      rw [hD', Prod.fst_iSup]
      refine mem_iUnion.2 ⟨((1 / 2, 1 / 2), (1, 0), X, d), ?_⟩
      rw [Prod.fst_iSup]
      exact mem_iUnion.2 ⟨rfl, r, hr, 1, one_pos, 1, one_pos, 0, rfl⟩
    have h5 := zigHeight_five_eighths
    have h8 : zigHeight (1 / 8) = 1 / 4 := by
      rw [zigHeight_of_le (by norm_num)]; norm_num
    have hs := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1)
      (hinj (hmem (1 / 8) (by norm_num)) (hmem (5 / 8) (by norm_num)) (h8.trans h5.symm))
    simp only [zigStrand, Bool.false_eq_true, if_false, add_right_inj, zigSlide] at hs
    rw [smoothStep_of_le (by norm_num) (by norm_num : (4 : ℝ) * (1 / 8) - 1 ≤ 1 / 3),
      smoothStep_of_le (by norm_num) (by norm_num : (4 : ℝ) * (1 / 8) - 2 ≤ 1 / 3),
      smoothStep_of_ge (by norm_num) (by norm_num : 2 / 3 ≤ (4 : ℝ) * (5 / 8) - 1)] at hs
    nlinarith [smoothStep_nonneg (1 / 3) (2 / 3) ((4 : ℝ) * (5 / 8) - 2)]

/-- For every colour and direction there are isomorphic diagrams, the first with one point at each
height and the second with a zigzag ribbon that passes one height more than once. -/
theorem exists_isomorphic_not_injOn_height (X : C) (d : Bool) :
    ∃ (A B : Boundary C) (D D' : Diagram A B), D.Isomorphic D' ∧
      InjOn (fun p : ℝ × ℝ × ℝ => p.2.2) D.support ∧
      ¬ InjOn (fun p : ℝ × ℝ × ℝ => p.2.2) D'.support := by
  obtain ⟨A, B, D, D', ⟨H, h⟩, h'⟩ := exists_isIsotopy_not_injOn_height X d
  exact ⟨A, B, D, D', isomorphic_of_isIsotopy h, h'⟩

/-! ### Crossings -/

/-- Two morphisms that compose to an identity still do so when each is replaced by a morphism that
is equal to it as an object of the arrow category. -/
theorem comp_eq_id_of_arrow_eq {T : Type*} [Category T] {a b a' b' : T} {f : a ⟶ b} {g : b ⟶ a}
    {f' : a' ⟶ b'} {g' : b' ⟶ a'} (hf : Arrow.mk f = Arrow.mk f') (hg : Arrow.mk g = Arrow.mk g')
    (h : f' ≫ g' = 𝟙 a') : f ≫ g = 𝟙 a := by
  obtain rfl : a = a' := congrArg Comma.left hf
  obtain rfl : b = b' := congrArg Comma.right hf
  rw [Arrow.mk_inj _ _ |>.1 hf, Arrow.mk_inj _ _ |>.1 hg]
  exact h

/-- A double crossing cannot be undone: let `V` be a linear ribbon category in which the double
braiding of the colours of two upward points is not the identity. Then the stack of the two
diagrams of crossing ribbons over these points, which cross twice in the same sense, is not
isomorphic to a diagram of vertical ribbons. So an isotopy does not let ribbons pass through one
another. -/
theorem not_isomorphic_doubleCrossing (k : Type w) [CommRing k] {V : Type u} [Category.{v} V]
    [MonoidalCategory V] [BraidedCategory V] [RightRigidCategory V] [Preadditive V] [Linear k V]
    [MonoidalPreadditive V] [MonoidalLinear k V] (θ : 𝟭 V ≅ 𝟭 V) (hθ : TensorCat.IsRibbon θ)
    {A B : Boundary V} {a b : (ℝ × ℝ) × (ℝ × ℝ) × V × Bool} (hA : A.pts = {a}) (ha : a.2.2.2 = true)
    (hB : B.pts = {b}) (hb : b.2.2.2 = true)
    (hne : (β_ a.2.2.1 b.2.2.1).hom ≫ (β_ b.2.2.1 a.2.2.1).hom ≠ 𝟙 (a.2.2.1 ⊗ b.2.2.1))
    {E₁ : Diagram (A.tensor B) (B.tensor A)} {E₂ : Diagram (B.tensor A) (A.tensor B)}
    {S E : Diagram (A.tensor B) (A.tensor B)} (h₁ : E₁.figure = Boundary.braidFigure A B)
    (h₂ : E₂.figure = Boundary.braidFigure B A) (hS : E₁.IsStack E₂ S) (hE : E.IsVertical) :
    ¬ S.Isomorphic E := by
  intro h
  obtain ⟨M, Br, Rg, ϑ, hC, -, F, hF, -, -, -, -, -, hobj, -⟩ :=
    (isCentredEvaluation_presentedVal hθ).exists_full_ribbon_functor k hθ
  let := M
  let := Br
  let P : RibbonCat k V := A
  let Q : RibbonCat k V := B
  obtain ⟨D₁, hD₁, e₁⟩ := hC.2.1 P Q
  obtain ⟨D₂, hD₂, e₂⟩ := hC.2.1 Q P
  have q₁ : D₁.hom k = E₁.hom k :=
    congrArg (fun q => Finsupp.single q (1 : k))
      (Quot.sound (isomorphic_of_figure_eq (h₁.trans hD₁.symm)))
  have q₂ : D₂.hom k = E₂.hom k :=
    congrArg (fun q => Finsupp.single q (1 : k))
      (Quot.sound (isomorphic_of_figure_eq (h₂.trans hD₂.symm)))
  rw [q₁] at e₁
  rw [q₂] at e₂
  have hcomp : RibbonCat.stackHom k (E₁.toHom k) (E₂.toHom k) = RibbonCat.idHom k (A.tensor B) := by
    rw [RibbonCat.stackHom_toHom k hS, RibbonCat.idHom_eq k hE, Diagram.toHom, Diagram.toHom,
      Quot.sound h]
  have hid : (β_ P Q).hom ≫ (β_ Q P).hom = 𝟙 (P ⊗ Q) := comp_eq_id_of_arrow_eq e₁ e₂ hcomp
  have hmap := congrArg F.map hid
  rw [F.map_comp, F.map_id, Functor.map_braiding, Functor.map_braiding] at hmap
  apply hne
  rw [← hobj P a hA ha, ← hobj Q b hB hb]
  have := congrArg (fun f => Functor.LaxMonoidal.μ F P Q ≫ f ≫ Functor.OplaxMonoidal.δ F P Q) hmap
  simpa using this

/-- An example: over two points coloured by the line of degree `1` among the vector spaces graded
by `ℤ/3`, braided by a cube root of unity, the double crossing exists and is not isomorphic to
the vertical ribbons. -/
theorem exists_doubleCrossing_not_isomorphic :
    ∃ (A B : Boundary RibbonTargets.GrVec3) (E₁ : Diagram (A.tensor B) (B.tensor A))
      (E₂ : Diagram (B.tensor A) (A.tensor B)) (S E : Diagram (A.tensor B) (A.tensor B)),
      E₁.figure = Boundary.braidFigure A B ∧ E₂.figure = Boundary.braidFigure B A ∧
        E₁.IsStack E₂ S ∧ E.IsVertical ∧ ¬ S.Isomorphic E := by
  let A : Boundary RibbonTargets.GrVec3 :=
    Boundary.single (1 / 2, 1 / 2) half_mem_openSquare (1, 0) (by simp) RibbonTargets.line1 true
  obtain ⟨E₁, h₁⟩ := exists_diagram_braiding A A
  obtain ⟨S, hS⟩ := E₁.exists_isStack E₁
  obtain ⟨E, hE⟩ := (A.tensor A).exists_isVertical
  let θ : 𝟭 RibbonTargets.GrVec3 ≅ 𝟭 RibbonTargets.GrVec3 :=
    NatIso.ofComponents BalancedCategory.twist fun f => BalancedCategory.twist_naturality f
  have hθ : TensorCat.IsRibbon θ :=
    ⟨BalancedCategory.twist_tensor, fun X => (RibbonCategory.twist_rightDual X).symm⟩
  exact ⟨A, A, E₁, E₁, S, E, h₁, h₁, hS, hE,
    not_isomorphic_doubleCrossing ℂ (V := RibbonTargets.GrVec3) θ hθ (A := A) (B := A)
      (a := ((1 / 2, 1 / 2), (1, 0), RibbonTargets.line1, true))
      (b := ((1 / 2, 1 / 2), (1, 0), RibbonTargets.line1, true)) rfl rfl rfl rfl
      RibbonTargets.doubleBraiding_line1_ne h₁ h₁ hS hE⟩

/-! ### The time of an isotopy -/

/-- An isotopy starts where the diagram is: a deformation that does not change with time leads
only to the same ribbon graph, however far it moves the points. -/
theorem sameGraph_of_isIsotopy_static {H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {D D' : Diagram A B}
    (h : D.IsIsotopy H D') (hH : ∀ t p, H t p = H 0 p) : SameGraph D D' := by
  have e : H 1 = fun p => p := funext fun p => (hH 1 p).trans (h.2.1 p)
  rw [sameGraph_iff, h.2.2.2.2, e]
  exact congrArg _ (Figure.map_id _).symm

/-- Under an isotopy the path of each point of space is smooth in the time, so it has no
corners. -/
theorem contDiff_path_of_isIsotopy {H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {D D' : Diagram A B}
    (h : D.IsIsotopy H D') (p : ℝ × ℝ × ℝ) : ContDiff ℝ ∞ fun t => H t p :=
  h.1.comp (contDiff_id.prodMk contDiff_const)

/-- An isotopy stays in the cylinder over the square: it moves no point outside the open cube, so
none of the faces of the cube. -/
theorem eq_self_of_notMem_openCube {H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {D D' : Diagram A B}
    (h : D.IsIsotopy H D') (t : ℝ) {p : ℝ × ℝ × ℝ} (hp : p ∉ openCube) : H t p = p := by
  obtain ⟨-, -, ⟨K, -, hK, hfix⟩, -⟩ := h
  refine hfix t p fun hpK => hp ?_
  have h1 : p ∈ interior (Icc (0 : ℝ × ℝ × ℝ) 1) := interior_mono hK hpK
  have e : Icc (0 : ℝ × ℝ × ℝ) 1 = Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
    ext ⟨x, y, z⟩
    simp only [mem_Icc, Prod.le_def, Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one,
      mem_prod]
    tauto
  rw [e, interior_prod_eq, interior_prod_eq, interior_Icc] at h1
  simp only [openCube, openSquare, mem_ofPred_eq, mem_prod, mem_Ioo] at h1 ⊢
  tauto

/-! ### The square among the surfaces -/

/-- Two diagrams are isomorphic exactly when they can be deformed into each other through ribbon
diagrams with fixed ends, where diagrams with the same figure count as the same. -/
theorem isomorphic_iff_isDeformableTo {D D' : Diagram A B} : D.Isomorphic D' ↔ D.IsDeformableTo D' := by
  refine ⟨FurtherNotions.RibbonIsotopy.isDeformableTo_of_isomorphic, fun h => ?_⟩
  induction h with
  | rel D D' h =>
    rcases h with h | h
    · exact isomorphic_of_figure_eq h.symm
    · exact isomorphic_of_isotopic (.inr ⟨D, D', rfl, h, rfl⟩)
  | refl D => exact .refl D
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

open scoped Manifold in
/-- Reading the diagrams over the square as the diagrams over the open square of the plane is
onto, and under it isomorphism is isotopy of the diagrams over an oriented surface. -/
theorem isomorphic_iff_toSurface (A B : Boundary C) :
    (∀ S : SurfaceDiagram openSquareOpens A.toSurface B.toSurface,
        ∃ D : Diagram A B, D.toSurface = S) ∧
      ∀ D D' : Diagram A B,
        D.Isomorphic D' ↔ Published5.RibbonIsotopic D.toSurface D'.toSurface :=
  ⟨fun S => ⟨_, Diagram.surfaceEquiv.right_inv S⟩, fun _ _ =>
    isomorphic_iff_isDeformableTo.trans Published5.RibbonIsotopySanity.ribbonIsotopic_toSurface_iff.symm⟩

/-! ### The contact of ribbons and coupons -/

/-- A ribbon slides along the bases of two coupons, which bend away from it: the dumbbell, whose
straight ribbon continues its two flat coupons, is isomorphic to the dumbbell whose coupons are moved
sideways and curved where the ribbon is straight. -/
theorem isomorphic_dumbbellSlide (hA : A.pts = ∅) (hB : B.pts = ∅) (ε : Bool)
    (col : (dumbbellGraph ε).Colouring C) :
    (Diagram.dumbbell hA hB ε col : Diagram A B).Isomorphic
      (Diagram.dumbbellSlide hA hB ε col (1 / 6) (by norm_num)) :=
  Diagram.isomorphic_dumbbellSlide hA hB ε col

/-- Deformations of space keep the order of contact of a ribbon with its coupon, so they alone do not
give all isomorphisms: no succession of them leads from the dumbbell to the slid dumbbell. -/
theorem not_eqvGen_isIsotopy_dumbbellSlide (hA : A.pts = ∅) (hB : B.pts = ∅) (ε : Bool)
    (col : (dumbbellGraph ε).Colouring C) :
    ¬ Relation.EqvGen (fun F G : Diagram A B => ∃ H, F.IsIsotopy H G) (Diagram.dumbbell hA hB ε col)
        (Diagram.dumbbellSlide hA hB ε col (1 / 6) (by norm_num)) ∧
      (Diagram.dumbbell hA hB ε col : Diagram A B).Isomorphic
        (Diagram.dumbbellSlide hA hB ε col (1 / 6) (by norm_num)) :=
  ⟨Diagram.not_eqvGen_isIsotopy_dumbbellSlide hA hB ε col, isomorphic_dumbbellSlide hA hB ε col⟩

/-! ### The parameters of coupons -/

/-- New parameters of a coupon fix its four corners: they keep each base and its direction. So the
mirror images of the unit square are no new parameters. -/
theorem eq_self_of_keepsBases {ρ : unitSquare ≃ₜ unitSquare} (h : KeepsBases ρ) {q : unitSquare}
    (h1 : (q : ℝ × ℝ).1 = 0 ∨ (q : ℝ × ℝ).1 = 1) (h2 : (q : ℝ × ℝ).2 = 0 ∨ (q : ℝ × ℝ).2 = 1) :
    ρ q = q := by
  obtain ⟨top, ht⟩ : ∃ top, (q : ℝ × ℝ).2 = level top :=
    h2.elim (fun h => ⟨false, h⟩) fun h => ⟨true, h⟩
  have h3 := (h.1 q top).2 ht
  have h4 : (ρ.symm q : ℝ × ℝ).2 = level top := (h.1 _ top).1 (by rwa [ρ.apply_symm_apply])
  refine Subtype.ext (Prod.ext ?_ (h3.trans ht.symm))
  rcases h1 with h1 | h1
  · have h5 := h.2 q (ρ.symm q) top ht h4 (h1.trans_le (ρ.symm q).2.1.1)
    rw [ρ.apply_symm_apply] at h5
    exact le_antisymm h5 (h1.trans_le (ρ q).2.1.1)
  · have h5 := h.2 (ρ.symm q) q top h4 ht ((ρ.symm q).2.1.2.trans_eq h1.symm)
    rw [ρ.apply_symm_apply] at h5
    exact le_antisymm ((ρ q).2.1.2.trans_eq h1.symm) h5

/-- A change of parameters of a coupon that moves the points of its bases along the bases. -/
theorem exists_keepsBases_of_strictMonoOn {r : ℝ → ℝ} (hr : Continuous r)
    (hm : StrictMonoOn r (Icc 0 1)) (h0 : r 0 = 0) (h1 : r 1 = 1) :
    ∃ ρ, KeepsBases ρ ∧ ∀ q : unitSquare, (ρ q : ℝ × ℝ) = (r (q : ℝ × ℝ).1, (q : ℝ × ℝ).2) := by
  have hmem : ∀ x ∈ Icc (0 : ℝ) 1, r x ∈ Icc (0 : ℝ) 1 := fun x hx =>
    ⟨h0 ▸ hm.monotoneOn (left_mem_Icc.2 zero_le_one) hx hx.1,
      h1 ▸ hm.monotoneOn hx (right_mem_Icc.2 zero_le_one) hx.2⟩
  let F : unitSquare → unitSquare := fun q => ⟨(r q.1.1, q.1.2), hmem _ q.2.1, q.2.2⟩
  have hF : Function.Bijective F := by
    refine ⟨fun q q' h => ?_, fun q => ?_⟩
    · obtain ⟨h2, h3⟩ := Prod.mk.inj (congrArg Subtype.val h)
      exact Subtype.ext (Prod.ext (hm.injOn q.2.1 q'.2.1 h2) h3)
    · have hq : q.1.1 ∈ Icc (r 0) (r 1) := by
        rw [h0, h1]
        exact q.2.1
      obtain ⟨x, hx, h⟩ := intermediate_value_Icc zero_le_one hr.continuousOn hq
      exact ⟨⟨(x, q.1.2), hx, q.2.2⟩, Subtype.ext (Prod.ext h rfl)⟩
  have : CompactSpace unitSquare :=
    isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)
  have hc : Continuous (Equiv.ofBijective F hF) :=
    ((hr.comp continuous_subtype_val.fst).prodMk continuous_subtype_val.snd).subtype_mk _
  exact ⟨hc.homeoOfEquivCompactToT2, ⟨fun _ _ => Iff.rfl, fun q q' _ _ _ h =>
    hm.monotoneOn q.2.1 q'.2.1 h⟩, fun _ => rfl⟩

/-- A deformation of space slides a ribbon along the base of its coupon: it leads from the diagram of a
morphism `f` to the diagram whose coupon is pushed sideways a little while the two ribbons stay in
their places. In the one diagram the ribbons are attached to the middle of the bases and in the other
beside it. -/
theorem exists_isIsotopy_slidElementary {X Y : C} (f : X ⟶ Y) :
    ∃ ε > 0, ∀ (a : ℝ) (ha : a ∈ Ioo (0 : ℝ) (1 / 2)), |a - 1 / 4| < ε →
      ∃ H, (Diagram.elementary f).IsIsotopy H (slidElementary f ha) := by
  let c : ℝ × ℝ × ℝ := (1 / 2, 1 / 2, 1 / 2)
  let β : ContDiffBump c := ⟨3 / 10, 2 / 5, by norm_num, by norm_num⟩
  let g : ℝ × ℝ × ℝ → ℝ := fun p => β p * (p.2.1 - 1 / 2) ^ 2
  have hg : ContDiff ℝ ∞ g := β.contDiff.mul ((contDiff_snd.fst.sub contDiff_const).pow 2)
  have hgd : Differentiable ℝ g := hg.differentiable (by simp)
  have hgc : HasCompactSupport g := β.hasCompactSupport.mul_right
  obtain ⟨M, hM⟩ := (hgc.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (hg.continuous_fderiv (by simp))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hdist : ∀ p : ℝ × ℝ × ℝ,
      dist p c = max |p.1 - 1 / 2| (max |p.2.1 - 1 / 2| |p.2.2 - 1 / 2|) := by
    intro p
    rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
  refine ⟨1 / (16 * (M + 2)), by positivity, fun a ha hlt => ?_⟩
  -- the push of the points near the coupon
  let k : ℝ := 16 * (a - 1 / 4)
  have hk : |k| * (M + 2) < 1 := by
    rw [lt_div_iff₀ (by positivity)] at hlt
    simp only [k, abs_mul, Nat.abs_ofNat]
    linarith
  let H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun t p => (p.1, p.2.1 + t * k * g p, p.2.2)
  have hH : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => H z.1 z.2 :=
    contDiff_snd.fst.prodMk ((contDiff_snd.snd.fst.add ((contDiff_fst.mul contDiff_const).mul
      (hg.comp contDiff_snd))).prodMk contDiff_snd.snd.snd)
  have hHd : ∀ t p v, fderiv ℝ (H t) p v = (v.1, v.2.1 + t * k * fderiv ℝ g p v, v.2.2) := by
    intro t p v
    have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).prodMk
      (((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).fst.add ((hgd p).hasFDerivAt.const_mul (t * k))).prodMk
        (hasFDerivAt_snd (𝕜 := ℝ) (p := p)).snd)
    exact congrArg (fun L : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ => L v) h.fderiv
  have htk : ∀ t ∈ Icc (0 : ℝ) 1, |t * k| ≤ |k| := fun t ht => by
    rw [abs_mul, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (abs_nonneg k) ht.2
  have hkM : |k| * M < 1 := by nlinarith [abs_nonneg k]
  have hk2 : |k| < 1 / 2 := by nlinarith [abs_nonneg k]
  -- the points near the faces of the cube do not move
  have hg0 : ∀ p : ℝ × ℝ × ℝ, 2 / 5 ≤ max |p.1 - 1 / 2| (max |p.2.1 - 1 / 2| |p.2.2 - 1 / 2|) →
      g p = 0 := fun p hp => by
    simp only [g, β.zero_of_le_dist ((hdist p).symm ▸ hp), zero_mul]
  have hH0 : ∀ t p, g p = 0 → H t p = p := fun t p hp => by simp [H, hp]
  have hedge : ∀ x : ℝ, x ∉ Ioo (1 / 10 : ℝ) (9 / 10) → 2 / 5 ≤ |x - 1 / 2| := fun x hx => by
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at hx
    rw [le_abs]
    rcases hx with hx | hx
    · right; linarith
    · left; linarith
  -- the ribbons do not move
  have hmid : ∀ t (p : ℝ × ℝ × ℝ), p.2.1 = 1 / 2 → H t p = p ∧ ∀ v, fderiv ℝ (H t) p v = v := by
    intro t p hp
    have h0 : g p = 0 := by simp [g, hp]
    have h1 : fderiv ℝ g p = 0 := IsLocalMin.fderiv_eq_zero (Filter.Eventually.of_forall fun q => by
      rw [h0]
      exact mul_nonneg β.nonneg (sq_nonneg _))
    exact ⟨hH0 t p h0, fun v => by rw [hHd, h1]; simp⟩
  have hrib : ∀ z ∈ (Diagram.elementary f).figure.1, z.1.2.1 = 1 / 2 := by
    rintro _ ⟨r, s, -, u, -, w, -, x, rfl⟩
    show (Diagram.legStrand r s).2.1 = 1 / 2
    fin_cases r
    · exact congrArg (fun p => p.2.1) (Diagram.legStrand_zero_apply s)
    · exact congrArg (fun p => p.2.1) (Diagram.legStrand_one_apply s)
  have hpos : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p, 0 < 1 + t * k * fderiv ℝ g p (0, 1, 0) := by
    intro t ht p
    have h1 : |fderiv ℝ g p (0, 1, 0)| ≤ M := by
      have := (fderiv ℝ g p).le_of_opNorm_le (hM p) (0, 1, 0)
      simpa [Prod.norm_def] using this
    have h2 : |t * k * fderiv ℝ g p (0, 1, 0)| ≤ |k| * M := by
      rw [abs_mul]
      exact mul_le_mul (htk t ht) h1 (abs_nonneg _) (abs_nonneg _)
    linarith [neg_abs_le (t * k * fderiv ℝ g p (0, 1, 0))]
  have hst : ∀ t ∈ Icc (0 : ℝ) 1, InjOn (H t) (Diagram.elementary f).support ∧
      (∃ δ > 0, ∀ p : ℝ × ℝ × ℝ, (p.2.2 ≤ δ ∨ 1 - δ ≤ p.2.2) → H t p = p) ∧
      (∀ p ∈ (Diagram.elementary f).support, p ∈ openCube → H t p ∈ openCube) ∧
      (∀ z ∈ (Diagram.elementary f).figure.1,
        LinearIndependent ℝ ![fderiv ℝ (H t) z.1 z.2.1, fderiv ℝ (H t) z.1 z.2.2.1]) ∧
      (∀ c, ∀ q ∈ unitSquare,
        0 < det3 (fderiv ℝ (H t) ((Diagram.elementary f).plaque c q) (1, 0, 0))
        (fderiv ℝ (H t) ((Diagram.elementary f).plaque c q) (0, 1, 0))
        (fderiv ℝ (H t) ((Diagram.elementary f).plaque c q) (0, 0, 1))) ∧
      ∀ c, ∀ q ∈ unitSquare, 0 < (fderiv ℝ (H t) ((Diagram.elementary f).plaque c q)
        (fderiv ℝ ((Diagram.elementary f).plaque c) q (0, 1))).2.2 := by
    intro t ht
    refine ⟨fun p _ q _ hpq => ?_, ⟨1 / 10, by norm_num, fun p hp => hH0 t p (hg0 p ?_)⟩,
      fun p _ hp => ?_, fun z hz => ?_, fun c q _ => ?_, fun c q hq => ?_⟩
    · obtain ⟨e1, e2, e3⟩ :
          p.1 = q.1 ∧ p.2.1 + t * k * g p = q.2.1 + t * k * g q ∧ p.2.2 = q.2.2 := by
        simpa [H] using hpq
      have h1 := convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun x _ => hgd x)
        (fun x _ => hM x) (mem_univ p) (mem_univ q)
      have h2 : ‖q - p‖ = |q.2.1 - p.2.1| := by
        simp [Prod.norm_def, e1, e3]
      rw [h2, Real.norm_eq_abs] at h1
      have h3 : |q.2.1 - p.2.1| = |t * k| * |g q - g p| := by
        rw [← abs_mul, abs_sub_comm]
        congr 1
        linarith
      have h4 : |q.2.1 - p.2.1| = 0 := by
        nlinarith [htk t ht, abs_nonneg (q.2.1 - p.2.1), abs_nonneg (g q - g p), abs_nonneg k,
          abs_nonneg (t * k), mul_le_mul (htk t ht) h1 (abs_nonneg _) (abs_nonneg _)]
      exact Prod.ext e1 (Prod.ext (by linarith [abs_eq_zero.1 h4]) e3)
    · refine le_max_of_le_right (le_max_of_le_right (hedge _ fun h => ?_))
      rcases hp with hp | hp <;> linarith [h.1, h.2]
    · by_cases h0 : g p = 0
      · rwa [hH0 t p h0]
      have h1 : |p.2.1 - 1 / 2| < 2 / 5 := by
        by_contra h1
        exact h0 (hg0 p (le_max_of_le_right (le_max_of_le_left (not_lt.1 h1))))
      have h2 : |t * k * g p| ≤ 1 / 2 * (2 / 5) ^ 2 := by
        rw [abs_mul, abs_mul (β p), abs_of_nonneg β.nonneg, abs_pow]
        refine mul_le_mul ((htk t ht).trans hk2.le) ?_ (mul_nonneg β.nonneg (by positivity))
          (by norm_num)
        exact (mul_le_of_le_one_left (by positivity) β.le_one).trans
          (pow_le_pow_left₀ (abs_nonneg _) h1.le 2)
      obtain ⟨h3, h4⟩ := abs_le.1 h2
      obtain ⟨h5, h6⟩ := abs_lt.1 h1
      exact ⟨⟨hp.1.1, by constructor <;> linarith⟩, hp.2⟩
    · rw [(hmid t z.1 (hrib z hz)).2, (hmid t z.1 (hrib z hz)).2]
      exact Diagram.linearIndependent_of_mem_figure _ hz
    · simp only [hHd, det3]
      have := hpos t ht ((Diagram.elementary f).plaque c q)
      simpa using this
    · rw [hHd]
      exact Diagram.midPlaque_upward q
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨E, hE⟩ := (Diagram.elementary f).exists_map (contDiff_slice hH 1) (hst 1 h1).1
    (hst 1 h1).2.1 (hst 1 h1).2.2.1 (hst 1 h1).2.2.2.1 (hst 1 h1).2.2.2.2.1 (hst 1 h1).2.2.2.2.2
  have hout : ∀ t, ∀ p ∉ openCube, H t p = p := by
    refine fun t p hp => hH0 t p (hg0 p ?_)
    by_contra h
    rw [not_le, max_lt_iff, max_lt_iff] at h
    have h2 := fun x hx => not_imp_comm.1 (hedge x) (not_le.2 hx)
    exact hp ⟨⟨Ioo_subset_Ioo (by norm_num) (by norm_num) (h2 _ h.1),
      Ioo_subset_Ioo (by norm_num) (by norm_num) (h2 _ h.2.1)⟩,
      Ioo_subset_Ioo (by norm_num) (by norm_num) (h2 _ h.2.2)⟩
  obtain ⟨i1, i2, i3, i4, -⟩ := Diagram.isIsotopy_of_maps hH (fun p => by simp [H]) hout hst hE
  refine ⟨H, i1, i2, i3, i4, ?_⟩
  -- the moved coupon is the rectangle with other parameters
  have hm : StrictMonoOn (fun x => x - k / 2 * (x * (1 - x))) (Icc 0 1) := by
    intro x hx y hy hxy
    obtain ⟨h2, h3⟩ := abs_lt.1 hk2
    have h4 : 0 < 1 - k / 2 * (1 - x - y) := by nlinarith [hx.1, hx.2, hy.1, hy.2]
    have h5 := mul_pos (sub_pos.2 hxy) h4
    simp only
    linarith
  obtain ⟨ρ, hρ, hρe⟩ := exists_keepsBases_of_strictMonoOn (by fun_prop) hm (by simp) (by simp)
  have e : unitSquare.domRestrict (flatPlaque (1 / 2, a, 1 / 3) (1 / 2) (1 / 3)) ∘ ρ =
      H 1 ∘ unitSquare.domRestrict Diagram.midPlaque := by
    funext q
    have hβ : β (Diagram.midPlaque q) = 1 := by
      refine β.one_of_mem_closedBall ?_
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := q.2
      rw [Metric.mem_closedBall, hdist, Diagram.midPlaque_apply]
      refine max_le (by norm_num) (max_le ?_ ?_) <;> rw [abs_le] <;> constructor <;>
      simp only [] <;> linarith
    simp only [Function.comp_apply, domRestrict_apply, hρe, H, g, hβ]
    simp only [flatPlaque, Diagram.midPlaque_apply, k, Prod.mk.injEq, true_and, and_true]
    ring
  have e' : unitSquare.domRestrict (flatPlaque (1 / 2, a, 1 / 3) (1 / 2) (1 / 3)) =
      (H 1 ∘ unitSquare.domRestrict Diagram.midPlaque) ∘ ρ.symm := by
    rw [← e]
    funext q
    exact congrArg _ (ρ.apply_symm_apply q).symm
  have hribbons :
      ((Diagram.elementary f).figure.map (H 1)).1 = (Diagram.elementary f).figure.1 := by
    refine (image_congr fun z hz => ?_).trans (image_id _)
    rw [(hmid 1 z.1 (hrib z hz)).1, (hmid 1 z.1 (hrib z hz)).2, (hmid 1 z.1 (hrib z hz)).2]
    rfl
  have hcoupon : ((Diagram.elementary f).figure.map (H 1)).2 =
      {(H 1 ∘ unitSquare.domRestrict Diagram.midPlaque, Arrow.mk f)} := by
    rw [Figure.map, Diagram.elementary_figure_snd, image_singleton]
  rw [slidElementary_figure, forgetParameters_eq_iff, hribbons, hcoupon]
  refine ⟨rfl, ?_, ?_⟩
  · rintro _ rfl
    exact ⟨ρ, hρ, congrArg (·, Arrow.mk f) e⟩
  · rintro _ rfl
    exact ⟨ρ.symm, hρ.symm, congrArg (·, Arrow.mk f) e'.symm⟩

/-- A ribbon slides along the base of its coupon: the diagram of a morphism `f` is isomorphic to the
diagram whose coupon is pushed sideways a little while the two ribbons stay in their places. -/
theorem exists_isomorphic_slidElementary {X Y : C} (f : X ⟶ Y) :
    ∃ ε > 0, ∀ (a : ℝ) (ha : a ∈ Ioo (0 : ℝ) (1 / 2)), |a - 1 / 4| < ε →
      (Diagram.elementary f).Isomorphic (slidElementary f ha) := by
  obtain ⟨ε, hε, h⟩ := exists_isIsotopy_slidElementary f
  refine ⟨ε, hε, fun a ha h' => ?_⟩
  obtain ⟨H, h⟩ := h a ha h'
  exact isomorphic_of_isIsotopy h

/-! ### Deformation through ribbon graphs -/

/-- Isomorphic diagrams can be deformed into each other through ribbon diagrams with fixed ends, and
so can two diagrams that differ only in the parameters of their coupons. -/
theorem isDeformableTo_of_isomorphic_or_sameGraph {D D' : Diagram A B}
    (h : D.Isomorphic D' ∨ SameGraph D D') : D.IsDeformableTo D' :=
  h.elim FurtherNotions.RibbonIsotopy.isDeformableTo_of_isomorphic fun h =>
    FurtherNotions.CouponTurn.isDeformableTo_of_isSameCoupon h.1 h.2.1 h.2.2

/-- The functor `F` on the diagrams up to isomorphism has the properties that the theorem of
Reshetikhin and Turaev gives it: it is a full, linear and braided functor that carries the twist of
ribbons to the twist `θ` and is surjective on objects; it sends a boundary with a single upward
point to the colour of the point, and an elementary ribbon graph with one ribbon on each base of its
coupon to the colour of the coupon. -/
def IsEvaluation (k : Type w) [CommRing k] {V : Type u} [Category.{v} V] [MonoidalCategory V]
    [BraidedCategory V] [RightRigidCategory V] [Preadditive V] [Linear k V] (θ : 𝟭 V ≅ 𝟭 V)
    (F : RibbonCat k V ⥤ V) : Prop :=
  ∃ (M : MonoidalCategory (RibbonCat k V)) (Br : BraidedCategory (RibbonCat k V))
    (Rg : RightRigidCategory (RibbonCat k V)) (ϑ : 𝟭 (RibbonCat k V) ≅ 𝟭 (RibbonCat k V))
    (_ : F.Braided) (_ : F.Additive),
    RibbonCat.IsCrossingTwist M Br Rg ϑ ∧ TensorCat.IsRibbon ϑ ∧ F.Linear k ∧
      TensorCat.IsRibbonFunctor F ϑ θ ∧ F.Full ∧ Function.Surjective F.obj ∧
      (∀ (A : RibbonCat k V) (a : (ℝ × ℝ) × (ℝ × ℝ) × V × Bool),
        Boundary.pts A = {a} → a.2.2.2 = true → F.obj A = a.2.2.1) ∧
      ∀ (A B : RibbonCat k V) (D : Diagram A B) (c : Fin D.graph.coupons)
        (r r' : Fin D.graph.ribbons), D.IsElementaryGraph c →
        D.graph.dir r = true → D.graph.dir r' = true →
        D.graph.legs c false = [(r, true)] → D.graph.legs c true = [(r', false)] →
        Arrow.mk (F.map (D.hom k)) = Arrow.mk (D.colouring.coupon c)

/-- The ribbon functor does not see how coupons are parametrised, nor where on its base a ribbon is
attached: it takes one value on diagrams with the same ribbons and coupons, and on diagrams that can
be deformed into each other through ribbon diagrams. -/
theorem exists_isEvaluation_map_eq (k : Type w) [CommRing k] (V : Type u) [Category.{v} V]
    [MonoidalCategory V] [BraidedCategory V] [RightRigidCategory V] [Preadditive V] [Linear k V]
    [MonoidalPreadditive V] [MonoidalLinear k V] (θ : 𝟭 V ≅ 𝟭 V) (hθ : TensorCat.IsRibbon θ) :
    ∃ F : RibbonCat k V ⥤ V, IsEvaluation k θ F ∧ ∀ (A B : RibbonCat k V) (D D' : Diagram A B),
      D.Isomorphic D' ∨ SameGraph D D' ∨ D.IsDeformableTo D' →
        F.map (D.hom k) = F.map (D'.hom k) := by
  obtain ⟨M, Br, Rg, ϑ, h₁, h₂, F, hB, hA, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ :=
    FurtherNotions.RibbonIsotopy.exists_invariant_ribbon_functor_eval k V θ hθ
  refine ⟨F, ⟨M, Br, Rg, ϑ, hB, hA, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, fun A B D D' h =>
    h₉ A B D D' ?_⟩
  rcases h with h | h | h
  exacts [isDeformableTo_of_isomorphic_or_sameGraph (.inl h),
    isDeformableTo_of_isomorphic_or_sameGraph (.inr h), h]

end IsotopySanity

end RibbonGraphB
