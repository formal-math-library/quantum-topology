import Canon.Diagram.Plane
import Canon.Topology.Knot.Khovanov.Diagram
import Canon.Topology.Knot.Khovanov.Diagram.Lemmas.TangencyCrossings
import Canon.Topology.Knot.Khovanov.Diagram.Widening.CheckIsotopicInSymm
import Canon.Lemmas.Khovanov.CircleReversal
import Canon.Lemmas.Khovanov.MirrorImage
import Canon.Lemmas.Khovanov.SpaceCurve
import Canon.Lemmas.Khovanov.TangencyPair
import Canon.Models.CableModels
import Canon.Models.HalfTurnCurl
import Canon.Models.KinkedUnknotResolutions
import Canon.Models.PlaneDiagramIsotopy
import Canon.Models.TrianglePair.PairTriangle

/-!
# Tests for plane diagrams of links

The diagrams of the tests: the link with no components, round circles (the round unknot of the
source, one component and no crossing), families of concentric circles, the kink (a figure eight
with one crossing, whose upper strand is fixed by the sign of a height factor) and the trefoil.

* Velocity: the round circle runs counterclockwise with velocity `2πρ (-sin 2πt, cos 2πt)`; the
  velocity is the derivative of the projected curve, never zero, and periodic.
* Image: the image of the round circle is the circle `x² + y² = ρ²`; the empty link has empty
  image; the image is compact and holds the double points.
* Double points: the round circle has none, the kink has the origin only, the trefoil has three,
  all positive; the finite set of double points is the set of double points.
* Over and under: at the double point of the kink the strand through the parameter `0` is the
  upper one when the height factor is positive, the other strand when it is negative; every
  double point has an upper and a lower strand, never exchanged, and exactly two points of the
  link lie over it.
* Planar isotopy: an equivalence relation; neither the height nor the radius of a round circle
  matters; it keeps the number of components and of double points, so the kink is not isotopic
  to the circle; it carries the upper strand of a double point to the upper strand, so the clasp
  is not isotopic to the diagram with the same picture in which one circle lies over the other;
  it keeps the direction of the curves, so the round circle is not isotopic to the same circle
  run clockwise, a diagram with the same picture, velocities reversed.
* Isotopy in a disc and the tangency move: two unit circles side by side, and the same circles
  after the southern one is pushed across the northern one inside a round disc, over it or under
  it.  The push is an isotopy in the disc and a tangency move, from no double point to two; the
  move is not a planar isotopy, does not go backwards, does not end at the clasp, adds two double
  points, keeps the others, and one arc passes over the other at both new double points.
* The curl move: a half turn of the upper part of a circle in a disc puts on one crossing of
  sign `1`, and in the mirror one of sign `-1`; a curl cannot be put on by a move from a diagram
  to itself, and it leaves the double points outside its disc alone.
* What the conditions exclude: each component is an embedded circle that is nowhere vertical, at
  most two points of the link lie over a point of the plane, and every crossing is right-handed
  or left-handed but not both.
* Comparison: the projected curves with the higher branch marked form a
  `Diagram.PlaneDiagram` with the same crossings and the same signs.
* The triangle move: three level circles of radius `5` meet in a triangle; turning the top one
  inside the unit disc reverses the order on each arc.  The triangle is not moved to itself, and
  a higher layer never passes under a lower one.
* Reidemeister moves: the three examples and their converses; they keep the number of components.
* Reversal of some components: the diagram keeps its picture, its double points and which branch
  is upper, and a double point changes its sign exactly when one of its two branches is run
  backwards; so the numbers of positive and negative double points move by the weighted number
  of those double points.  The clasp goes from two positive double points to two negative ones,
  and the pushed pair keeps one of each sign.
* Curvature: the velocity of a component is differentiable.
* Smoothings and the state sum: the round circle has one circle in its only resolution and the
  value `q + q⁻¹`; both kinks have that value too; the right-handed trefoil has the value
  `q + q³ + q⁵ - q⁹` and the empty link the value `1`.
* Leaving a disc: from the point `(1, 0)` of the unit circle the two legs leave the square with
  centre `(1, 0)` at `(0, 1)` and `(0, -1)`; from the crossing of the kink the four legs leave a
  round disc at four points; the exit point is unique, lies on the frontier of the disc and on
  the diagram, and a direction is needed.
-/

namespace Khovanov

namespace DiagramSanity

open Set Real SpaceCurve PlaneDiagram
open scoped ContDiff

/-! ### The diagrams of the tests -/

/-- The diagram of the link with no components. -/
def emptyDiagram : PlaneDiagram :=
  ⟨0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0, fun i => i.elim0, Set.finite_empty.subset fun _ ⟨i, _⟩ => Fin.elim0 i⟩

/-- The diagram of `n` concentric round circles: the circle `i` has radius `r i` and lies at the
height `z i`. -/
noncomputable def circles (n : ℕ) (r z : Fin n → ℝ) (hr : ∀ i, 0 < r i)
    (hinj : Function.Injective r) : PlaneDiagram :=
  ⟨n, fun i => circle (r i) (z i), fun i => contDiff_circle (r i) (z i),
    fun i => circle_periodic (r i) (z i), circles_eq hr hinj,
    fun i => deriv_circle_ne_zero (hr i).ne' (z i), circles_no_triple hr hinj,
    circles_transverse hr hinj, circles_finite hr hinj⟩

/-- The round circle of radius `ρ` at height `z`: a diagram of the unknot. -/
noncomputable def round (ρ z : ℝ) (hρ : 0 < ρ) : PlaneDiagram :=
  circles 1 (fun _ => ρ) (fun _ => z) (fun _ => hρ) (Function.injective_of_subsingleton _)

/-- The kink with height factor `c ≠ 0`: a diagram of the unknot with one crossing. -/
noncomputable def kinkDiagram (c : ℝ) (hc : c ≠ 0) : PlaneDiagram :=
  ⟨1, fun _ => kink c, fun _ => contDiff_kink c, fun _ => kink_periodic c,
    fun _ _ _ _ h => ⟨Subsingleton.elim _ _, kink_eq hc h⟩, fun _ => deriv_kink_ne_zero c,
    fun _ _ _ _ _ _ => kink_no_triple, fun _ _ _ _ => kink_transverse,
    (Set.finite_singleton ((0 : ℝ), (0 : ℝ))).subset fun _ ⟨_, _, s, t, h⟩ =>
      (kink_crossings hc).subset ⟨s, t, h⟩⟩

/-- Two unit circles side by side: the southern one about the origin, at height `e`, and the
northern one about `(0, 21/10)`, at height `0`.  Their pictures do not meet. -/
noncomputable def circlePair (e : ℝ) : PlaneDiagram :=
  ⟨2, TangencyPair.base e, TangencyPair.base_smooth e, TangencyPair.base_periodic e,
    TangencyPair.base_eq e, TangencyPair.base_deriv_ne_zero e, TangencyPair.base_no_triple e,
    TangencyPair.base_transverse e, TangencyPair.base_finite e⟩

/-- The two circles after the southern one, at height `e ≠ 0`, has been pushed across the
northern one: over it for `e > 0`, under it for `e < 0`. -/
noncomputable def pushedPair (e : ℝ) (he : e ≠ 0) : PlaneDiagram :=
  ⟨2, TangencyPair.pair fun _ => e, TangencyPair.pair_smooth contDiff_const,
    TangencyPair.pair_periodic fun _ => rfl, TangencyPair.pair_eq fun _ _ => he,
    TangencyPair.pair_deriv_ne_zero _, TangencyPair.pair_no_triple fun _ => rfl,
    TangencyPair.pair_transverse fun _ => rfl, TangencyPair.pair_finite fun _ => rfl⟩

/-- The height `cos 2πt` is periodic. -/
theorem cos_angle_periodic : Function.Periodic (fun t : ℝ => cos (2 * π * t)) 1 := fun t => by
  simp only [mul_add, mul_one, cos_add_two_pi]

/-- The height `cos 2πt` does not vanish where the two circles of the clasp meet in the plane. -/
theorem cos_angle_ne_zero (t : ℝ) (h : cos (2 * π * t) ^ 2 = 9 / 25) : cos (2 * π * t) ≠ 0 :=
  fun h0 => by
    rw [h0] at h
    norm_num at h

/-- The clasp, a diagram of the Hopf link with the picture of the pushed pair: the pushed circle
lies at the height `cos 2πt`, over the northern circle at the double point `(3/5, 13/10)` and
under it at `(-3/5, 13/10)`. -/
noncomputable def clasp : PlaneDiagram :=
  ⟨2, TangencyPair.pair fun t => cos (2 * π * t), TangencyPair.pair_smooth (by fun_prop),
    TangencyPair.pair_periodic cos_angle_periodic, TangencyPair.pair_eq cos_angle_ne_zero,
    TangencyPair.pair_deriv_ne_zero _, TangencyPair.pair_no_triple cos_angle_periodic,
    TangencyPair.pair_transverse cos_angle_periodic, TangencyPair.pair_finite cos_angle_periodic⟩

/-- The velocity of a component run backwards is the opposite of its velocity. -/
theorem deriv_comp_neg_fst (D : PlaneDiagram) (i : Fin D.n) (t : ℝ) :
    deriv (fun t => (D.toFun i (-t)).1) t = -deriv (fun t => (D.toFun i t).1) (-t) :=
  deriv_comp_neg (fun t => (D.toFun i t).1) t

/-- The diagram with every component run backwards: the same curves in space with the
opposite orientation. -/
def reverse (D : PlaneDiagram) : PlaneDiagram :=
  ⟨D.n, fun i t => D.toFun i (-t), fun i => (D.smooth i).comp contDiff_neg,
    fun i t => by
      have e := D.periodic i (-(t + 1))
      rw [show -(t + 1) + 1 = -t by ring] at e
      exact e.symm,
    fun i j s t h => by
      obtain ⟨hij, k, hk⟩ := D.eq i j (-s) (-t) h
      exact ⟨hij, -k, by push_cast; linarith⟩,
    fun i t => by
      rw [deriv_comp_neg_fst]
      exact neg_ne_zero.2 (D.deriv_ne_zero i (-t)),
    fun i j k s t u h h' => D.no_triple i j k (-s) (-t) (-u) h h',
    fun i j s t h hne => by
      rw [deriv_comp_neg_fst, deriv_comp_neg_fst]
      simpa using D.transverse i j (-s) (-t) h hne,
    D.finite.subset fun _ ⟨i, j, s, t, h1, h2, h3⟩ => ⟨i, j, -s, -t, h1, h2, h3⟩⟩

/-! ### Velocity -/

/-- **The round circle runs counterclockwise**: its velocity at the parameter `t` is
`2πρ (-sin 2πt, cos 2πt)`. -/
theorem round_velocity (ρ z : ℝ) (hρ : 0 < ρ) (t : ℝ) :
    (round ρ z hρ).velocity (0 : Fin 1) t =
      (-(2 * π * ρ) * sin (2 * π * t), 2 * π * ρ * cos (2 * π * t)) :=
  deriv_circle ρ z t

/-- The velocity is the derivative of the projection of the component to the plane. -/
theorem hasDerivAt_velocity (D : PlaneDiagram) (i : Fin D.n) (t : ℝ) :
    HasDerivAt (fun t => (D.toFun i t).1) (D.velocity i t) t :=
  (((contDiff_fst.comp (D.smooth i)).differentiable (by simp)) t).hasDerivAt

/-- A projection is an immersion: the velocity is never zero. -/
theorem velocity_ne_zero (D : PlaneDiagram) (i : Fin D.n) (t : ℝ) : D.velocity i t ≠ 0 :=
  D.deriv_ne_zero i t

/-- The velocity is periodic, as the component is. -/
theorem velocity_add_one (D : PlaneDiagram) (i : Fin D.n) (t : ℝ) :
    D.velocity i (t + 1) = D.velocity i t := by
  have h : (fun t => (D.toFun i (t + 1)).1) = fun t => (D.toFun i t).1 :=
    funext fun t => by rw [D.periodic i t]
  have e := deriv_comp_add_const (fun t => (D.toFun i t).1) 1 t
  rw [h] at e
  exact e.symm

/-- The two branches of the kink at its double point have the velocities `2π (1, 1)` and
`2π (1, -1)`. -/
theorem kinkDiagram_velocity (c : ℝ) (hc : c ≠ 0) :
    (kinkDiagram c hc).velocity (0 : Fin 1) 0 = (2 * π, 2 * π) ∧
      (kinkDiagram c hc).velocity (0 : Fin 1) (1 / 2) = (2 * π, -(2 * π)) := by
  have h : 2 * π * (1 / 2) = π := by ring
  refine ⟨(deriv_kink c 0).trans ?_, (deriv_kink c (1 / 2)).trans ?_⟩
  · rw [mul_zero, cos_zero, sin_zero]
    norm_num
  · rw [h, cos_pi, sin_pi]
    norm_num

/-! ### Image -/

/-- **The image of the round circle** of radius `ρ` is the circle `x² + y² = ρ²` of the plane. -/
theorem round_image (ρ z : ℝ) (hρ : 0 < ρ) :
    (round ρ z hρ).image = {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = ρ ^ 2} := by
  rw [← range_circle_fst hρ z]
  show (⋃ _ : Fin 1, range fun t => (circle ρ z t).1) = _
  exact iUnion_const _

/-- The link with no components has empty image. -/
theorem emptyDiagram_image : emptyDiagram.image = ∅ :=
  iUnion_of_empty (ι := Fin 0) _

/-- Every point of a component projects into the image. -/
theorem toFun_mem_image (D : PlaneDiagram) (i : Fin D.n) (t : ℝ) : (D.toFun i t).1 ∈ D.image :=
  mem_iUnion.2 ⟨i, t, rfl⟩

/-- The image of a diagram is compact. -/
theorem isCompact_image (D : PlaneDiagram) : IsCompact D.image := by
  have h : D.image = ⋃ i, (fun t => (D.toFun i t).1) '' Icc 0 (0 + 1) := by
    refine iUnion_congr fun i => ?_
    have hp : Function.Periodic (fun t => (D.toFun i t).1) 1 := fun t => by
      simp only [D.periodic i t]
    exact (hp.image_Icc one_pos 0).symm
  rw [h]
  exact isCompact_iUnion fun i =>
    isCompact_Icc.image (continuous_fst.comp (D.smooth i).continuous)

/-! ### Double points -/

/-- Concentric circles do not cross. -/
theorem circles_crossings (n : ℕ) (r z : Fin n → ℝ) (hr : ∀ i, 0 < r i)
    (hinj : Function.Injective r) : (circles n r z hr hinj).crossings = ∅ :=
  eq_empty_iff_forall_notMem.2 fun _ ⟨i, j, s, t, hs, ht, hne⟩ =>
    hne (circles_eq_of_fst_eq (i := i) (j := j) (s := s) (t := t) hr hinj (hs.trans ht.symm))

/-- **The round unknot has no crossing**, and one component. -/
theorem round_crossings (ρ z : ℝ) (hρ : 0 < ρ) :
    (round ρ z hρ).n = 1 ∧ (round ρ z hρ).crossings = ∅ :=
  ⟨rfl, circles_crossings 1 _ _ _ _⟩

/-- **The kink has one double point**, the origin. -/
theorem kinkDiagram_crossings (c : ℝ) (hc : c ≠ 0) :
    (kinkDiagram c hc).crossings = {((0 : ℝ), (0 : ℝ))} := by
  ext x
  constructor
  · rintro ⟨_, _, s, t, h⟩
    exact (kink_crossings hc).subset ⟨s, t, h⟩
  · intro hx
    obtain ⟨s, t, h⟩ := (kink_crossings hc).superset hx
    exact ⟨(0 : Fin 1), (0 : Fin 1), s, t, h⟩

/-- The double points lie on the image. -/
theorem crossings_subset_image (D : PlaneDiagram) : D.crossings ⊆ D.image :=
  fun _ ⟨i, _, s, _, hs, _⟩ => hs ▸ toFun_mem_image D i s

/-- The finite set of double points is the set of double points. -/
theorem coe_crossingFinset (D : PlaneDiagram) : (D.crossingFinset : Set (ℝ × ℝ)) = D.crossings :=
  Set.Finite.coe_toFinset _

/-- The round unknot: `n = 0` double points. -/
theorem round_crossingFinset (ρ z : ℝ) (hρ : 0 < ρ) : (round ρ z hρ).crossingFinset = ∅ :=
  Finset.coe_injective <| by
    rw [coe_crossingFinset, (round_crossings ρ z hρ).2, Finset.coe_empty]

/-- **The kink: `n = 1` double point.** -/
theorem kinkDiagram_crossingFinset (c : ℝ) (hc : c ≠ 0) :
    (kinkDiagram c hc).crossingFinset = {((0 : ℝ), (0 : ℝ))} :=
  Finset.coe_injective <| by
    rw [coe_crossingFinset, kinkDiagram_crossings, Finset.coe_singleton]

/-- **The trefoil**: the diagram of the right-handed trefoil has three double points, all
positive, `(n₊, n₋) = (3, 0)`; its mirror image has `(n₊, n₋) = (0, 3)`. -/
theorem trefoil_crossingFinset :
    CableModelsLift.posTrefoil.crossingFinset.card = 3 ∧
      (CableModelsLift.posTrefoil.numPos = 3 ∧ CableModelsLift.posTrefoil.numNeg = 0) ∧
      CableModelsLift.negTrefoil.crossingFinset.card = 3 ∧
      (CableModelsLift.negTrefoil.numPos = 0 ∧ CableModelsLift.negTrefoil.numNeg = 3) :=
  ⟨CableModelsLift.posTrefoil_card,
    ⟨CableModelsLift.posTrefoil_numPos, CableModelsLift.posTrefoil_numNeg⟩,
    CableModelsLift.negTrefoil_card, CableModelsLift.negTrefoil_numPos,
    CableModelsLift.negTrefoil_numNeg⟩

/-! ### Over and under -/

/-- **The upper strand of the kink**: when the height factor is positive, the strand through
the parameter `0` passes over the strand through the parameter `1/2` at the origin. -/
theorem kinkDiagram_isCrossing {c : ℝ} (hc : 0 < c) :
    (kinkDiagram c hc.ne').IsCrossing (0, 0) (0 : Fin 1) 0 (0 : Fin 1) (1 / 2) := by
  refine ⟨congrArg Prod.fst (kink_zero c), congrArg Prod.fst (kink_half c), ?_⟩
  show (kink c (1 / 2)).2 < (kink c 0).2
  rw [kink_half, kink_zero]
  linarith

/-- When the height factor is negative, the other strand is the upper one. -/
theorem kinkDiagram_isCrossing_of_neg {c : ℝ} (hc : c < 0) :
    (kinkDiagram c hc.ne).IsCrossing (0, 0) (0 : Fin 1) (1 / 2) (0 : Fin 1) 0 := by
  refine ⟨congrArg Prod.fst (kink_half c), congrArg Prod.fst (kink_zero c), ?_⟩
  show (kink c 0).2 < (kink c (1 / 2)).2
  rw [kink_half, kink_zero]
  linarith

/-- A point with an upper and a lower strand is a double point. -/
theorem mem_crossings_of_isCrossing {D : PlaneDiagram} {x : ℝ × ℝ} {i j : Fin D.n} {p q : ℝ}
    (h : D.IsCrossing x i p j q) : x ∈ D.crossings := by
  obtain ⟨hup, hlow, hlt⟩ := h
  exact ⟨i, j, p, q, hup, hlow, fun e => ne_of_gt hlt (congrArg Prod.snd e)⟩

/-- **Over and under data at every double point**: a point of the plane is a double point
exactly when one strand passes over another one there. -/
theorem mem_crossings_iff_exists_isCrossing (D : PlaneDiagram) (x : ℝ × ℝ) :
    x ∈ D.crossings ↔ ∃ i p j q, D.IsCrossing x i p j q := by
  constructor
  · rintro ⟨i, j, s, t, hs, ht, hne⟩
    have hheight : (D.toFun i s).2 ≠ (D.toFun j t).2 :=
      fun e => hne (Prod.ext (hs.trans ht.symm) e)
    rcases lt_or_gt_of_ne hheight with hlt | hgt
    · exact ⟨j, t, i, s, ht, hs, hlt⟩
    · exact ⟨i, s, j, t, hs, ht, hgt⟩
  · rintro ⟨i, p, j, q, h⟩
    exact mem_crossings_of_isCrossing h

/-- The upper and the lower strand are never exchanged. -/
theorem not_isCrossing_swap {D : PlaneDiagram} {x : ℝ × ℝ} {i j : Fin D.n} {p q : ℝ}
    (h : D.IsCrossing x i p j q) : ¬ D.IsCrossing x j q i p :=
  fun h' => lt_asymm h.2.2 h'.2.2

/-- **Exactly two points of the link lie over a double point**: the upper point and the lower
point are determined by the double point. -/
theorem isCrossing_unique {D : PlaneDiagram} {x : ℝ × ℝ} {i j i' j' : Fin D.n} {p q p' q' : ℝ}
    (h : D.IsCrossing x i p j q) (h' : D.IsCrossing x i' p' j' q') :
    D.toFun i p = D.toFun i' p' ∧ D.toFun j q = D.toFun j' q' := by
  have hne : D.toFun i p ≠ D.toFun j q := fun e => (ne_of_gt h.2.2) (congrArg Prod.snd e)
  have hne' : D.toFun i' p' ≠ D.toFun j' q' := fun e => (ne_of_gt h'.2.2) (congrArg Prod.snd e)
  have h1 := D.no_triple i j i' p q p' (h.1.trans h.2.1.symm) (h.1.trans h'.1.symm)
  have h2 := D.no_triple i j j' p q q' (h.1.trans h.2.1.symm) (h.1.trans h'.2.1.symm)
  rcases h1 with e | e | e
  · exact (hne e).elim
  · rcases h2 with e' | e' | e'
    · exact (hne e').elim
    · exact (hne' (e.symm.trans e')).elim
    · exact ⟨e, e'⟩
  · rcases h2 with e' | e' | e'
    · exact (hne e').elim
    · have l := h'.2.2
      rw [← e, ← e'] at l
      exact (lt_asymm h.2.2 l).elim
    · exact (hne' (e.symm.trans e')).elim

/-! ### Planar isotopy -/

/-- A diagram is isotopic to itself. -/
theorem isotopic_refl (D : PlaneDiagram) : D.Isotopic D :=
  ⟨fun _ => Homeomorph.refl _, continuous_snd, rfl, fun _ _ _ => ⟨Iff.rfl, fun _ h => h⟩,
    Equiv.refl _, fun _ => ⟨Homeomorph.refl ℝ, strictMono_id, fun _ => rfl, fun _ => rfl⟩⟩

/-- Planar isotopy is symmetric. -/
theorem isotopic_symm {D D' : PlaneDiagram} (h : D.Isotopic D') : D'.Isotopic D := by
  obtain ⟨h, hc, h0, hF, σ, hσ⟩ := h
  have hinv : ∀ y y' : (ℝ × ℝ) × ℝ, (((h 1).symm y).1 = ((h 1).symm y').1 ↔ y.1 = y'.1) ∧
      (y.1 = y'.1 → y.2 < y'.2 → ((h 1).symm y).2 < ((h 1).symm y').2) := by
    intro y y'
    have key := hF 1 ((h 1).symm y) ((h 1).symm y')
    simp only [Homeomorph.apply_symm_apply] at key
    refine ⟨key.1.symm, fun he hl => ?_⟩
    have hfib := key.1.1 he
    by_contra hn
    rcases (not_lt.1 hn).eq_or_lt with e | e
    · have e' : y' = y := (h 1).symm.injective (Prod.ext hfib.symm e)
      rw [e'] at hl
      exact lt_irrefl _ hl
    · have l := (hF 1 ((h 1).symm y') ((h 1).symm y)).2 hfib.symm e
      simp only [Homeomorph.apply_symm_apply] at l
      exact lt_asymm hl l
  refine ⟨fun t => (h 1).symm.trans (h (unitInterval.symm t)), ?_, ?_,
    fun t y y' => ⟨?_, fun he hl => ?_⟩, σ.symm, fun i => ?_⟩
  · exact hc.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
      ((h 1).symm.continuous.comp continuous_snd))
  · refine Homeomorph.ext fun y => ?_
    show h (unitInterval.symm 0) ((h 1).symm y) = y
    rw [unitInterval.symm_zero, Homeomorph.apply_symm_apply]
  · show (h (unitInterval.symm t) ((h 1).symm y)).1 = (h (unitInterval.symm t) ((h 1).symm y')).1 ↔
      y.1 = y'.1
    rw [(hF _ _ _).1, (hinv y y').1]
  · show (h (unitInterval.symm t) ((h 1).symm y)).2 < (h (unitInterval.symm t) ((h 1).symm y')).2
    exact (hF _ _ _).2 ((hinv y y').1.2 he) ((hinv y y').2 he hl)
  · obtain ⟨φ, hmono, hper, heq⟩ := hσ (σ.symm i)
    refine ⟨φ.symm, fun a b hab => ?_, fun s => ?_, fun s => ?_⟩
    · by_contra hle
      have e := hmono.monotone (not_lt.1 hle)
      rw [φ.apply_symm_apply, φ.apply_symm_apply] at e
      exact absurd hab (not_lt.2 e)
    · apply φ.injective
      rw [φ.apply_symm_apply, hper, φ.apply_symm_apply]
    · have e := heq (φ.symm s)
      rw [φ.apply_symm_apply, Equiv.apply_symm_apply] at e
      simp only [Homeomorph.trans_apply, unitInterval.symm_one, h0, Homeomorph.refl_apply]
      exact (h 1).symm_apply_eq.2 e.symm

/-- Planar isotopy is transitive. -/
theorem isotopic_trans {D D' D'' : PlaneDiagram} (h : D.Isotopic D') (h' : D'.Isotopic D'') :
    D.Isotopic D'' :=
  PlaneDiagramIsotopy.isotopic_trans h h'

/-- **The height of a round circle does not matter**: the round circles of one radius at two
heights are isotopic diagrams. -/
theorem round_isotopic (ρ z z' : ℝ) (hρ : 0 < ρ) : (round ρ z hρ).Isotopic (round ρ z' hρ) :=
  PlaneDiagramIsotopy.isotopic_of_verticalShear (fun _ => z' - z) continuous_const rfl
    fun _ _ => Prod.ext rfl (by simp [round, circles, circle])

/-- Isotopic diagrams have the same number of components. -/
theorem n_eq_of_isotopic {D D' : PlaneDiagram} (h : D.Isotopic D') : D.n = D'.n := by
  obtain ⟨-, -, -, -, σ, -⟩ := h
  exact Fin.equiv_iff_eq.1 ⟨σ⟩

/-- **Isotopic diagrams have the same number of double points.** -/
theorem ncard_crossings_eq_of_isotopic {D D' : PlaneDiagram} (h : D.Isotopic D') :
    D.crossings.ncard = D'.crossings.ncard := by
  obtain ⟨h, -, -, hF, σ, hσ⟩ := h
  have hg : ∀ y : (ℝ × ℝ) × ℝ, (h 1 y).1 = (h 1 (y.1, 0)).1 := fun y => (hF 1 y (y.1, 0)).1.2 rfl
  have ginj : Function.Injective fun p : ℝ × ℝ => (h 1 (p, 0)).1 :=
    fun p p' e => (hF 1 (p, 0) (p', 0)).1.1 e
  have himg : (fun p : ℝ × ℝ => (h 1 (p, 0)).1) '' D.crossings = D'.crossings := by
    ext x'
    constructor
    · rintro ⟨x, ⟨i, j, s, t, hs, ht, hne⟩, rfl⟩
      obtain ⟨φ, -, -, hφ⟩ := hσ i
      obtain ⟨ψ, -, -, hψ⟩ := hσ j
      refine ⟨σ i, σ j, φ s, ψ t, ?_, ?_, ?_⟩
      · rw [← hφ, hg, hs]
      · rw [← hψ, hg, ht]
      · rw [← hφ, ← hψ]
        exact fun e => hne ((h 1).injective e)
    · rintro ⟨i', j', s', t', hs, ht, hne⟩
      obtain ⟨φ, -, -, hφ⟩ := hσ (σ.symm i')
      obtain ⟨ψ, -, -, hψ⟩ := hσ (σ.symm j')
      have e1 : D'.toFun i' s' = h 1 (D.toFun (σ.symm i') (φ.symm s')) := by
        rw [hφ, Equiv.apply_symm_apply, φ.apply_symm_apply]
      have e2 : D'.toFun j' t' = h 1 (D.toFun (σ.symm j') (ψ.symm t')) := by
        rw [hψ, Equiv.apply_symm_apply, ψ.apply_symm_apply]
      refine ⟨(D.toFun (σ.symm i') (φ.symm s')).1,
        ⟨σ.symm i', σ.symm j', φ.symm s', ψ.symm t', rfl, ?_, fun e => hne ?_⟩, ?_⟩
      · apply ginj
        show (h 1 ((D.toFun (σ.symm j') (ψ.symm t')).1, 0)).1 =
          (h 1 ((D.toFun (σ.symm i') (φ.symm s')).1, 0)).1
        rw [← hg, ← hg, ← e1, ← e2, hs, ht]
      · rw [e1, e2, e]
      · show (h 1 ((D.toFun (σ.symm i') (φ.symm s')).1, 0)).1 = x'
        rw [← hg, ← e1, hs]
  rw [← himg, Set.ncard_image_of_injective _ ginj]

/-- **A curl is not removed by a planar isotopy**: the round circle and the kink are not
isotopic diagrams. -/
theorem not_isotopic_round_kinkDiagram (ρ z c : ℝ) (hρ : 0 < ρ) (hc : c ≠ 0) :
    ¬ (round ρ z hρ).Isotopic (kinkDiagram c hc) := fun h => by
  have e := ncard_crossings_eq_of_isotopic h
  rw [(round_crossings ρ z hρ).2, kinkDiagram_crossings, ncard_empty, ncard_singleton] at e
  exact zero_ne_one e

/-- **The radius of a round circle does not matter**: the isotopy scales the plane. -/
theorem round_isotopic_round (ρ ρ' z : ℝ) (hρ : 0 < ρ) (hρ' : 0 < ρ') :
    (round ρ z hρ).Isotopic (round ρ' z hρ') := by
  have ha : ∀ t : unitInterval, (1 : ℝ) + t * (ρ' / ρ - 1) ≠ 0 := fun t => by
    have h1 : 0 < ρ' / ρ := div_pos hρ' hρ
    nlinarith [t.2.1, t.2.2, mul_nonneg t.2.1 h1.le]
  refine ⟨fun t => (Homeomorph.smulOfNeZero _ (ha t)).prodCongr (Homeomorph.refl ℝ), ?_, ?_,
    fun t y y' => ⟨?_, fun _ h => h⟩, Equiv.refl _, fun _ => ⟨Homeomorph.refl ℝ, strictMono_id,
      fun _ => rfl, fun s => ?_⟩⟩
  · change Continuous fun p : unitInterval × ((ℝ × ℝ) × ℝ) =>
      (((1 : ℝ) + p.1 * (ρ' / ρ - 1)) • p.2.1, p.2.2)
    fun_prop
  · refine Homeomorph.ext fun y => ?_
    change (((1 : ℝ) + ((0 : unitInterval) : ℝ) * (ρ' / ρ - 1)) • y.1, y.2) = y
    rw [Set.Icc.coe_zero, zero_mul, add_zero, one_smul]
  · change ((1 : ℝ) + t * (ρ' / ρ - 1)) • y.1 = ((1 : ℝ) + t * (ρ' / ρ - 1)) • y'.1 ↔ y.1 = y'.1
    exact (smul_right_injective _ (ha t)).eq_iff
  · change ((((1 : ℝ) + ((1 : unitInterval) : ℝ) * (ρ' / ρ - 1)) • (circle ρ z s).1,
      (circle ρ z s).2) : (ℝ × ℝ) × ℝ) = circle ρ' z s
    rw [Set.Icc.coe_one, one_mul, add_sub_cancel]
    simp only [circle, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq, and_true]
    exact ⟨by field_simp, by field_simp⟩

/-- **A planar isotopy respects over and under**: it matches the components and the parameters
of the two diagrams, in their order, so that the upper and the lower strand of a double point
go to the upper and the lower strand of a double point. -/
theorem exists_isCrossing_of_isotopic {D D' : PlaneDiagram} (h : D.Isotopic D') :
    ∃ (σ : Fin D.n ≃ Fin D'.n) (φ : Fin D.n → ℝ ≃ₜ ℝ), (∀ i, StrictMono (φ i)) ∧
      ∀ x i p j q, D.IsCrossing x i p j q →
        ∃ x', D'.IsCrossing x' (σ i) (φ i p) (σ j) (φ j q) := by
  obtain ⟨h, -, -, hF, σ, hσ⟩ := h
  choose φ hmono _ hφ using hσ
  refine ⟨σ, φ, hmono, fun x i p j q hx => ⟨(D'.toFun (σ i) (φ i p)).1, rfl, ?_, ?_⟩⟩
  · rw [← hφ, ← hφ]
    exact (hF 1 _ _).1.2 (hx.2.1.trans hx.1.symm)
  · rw [← hφ, ← hφ]
    exact (hF 1 _ _).2 (hx.2.1.trans hx.1.symm) hx.2.2

/-- **The clasp**: at the double point `(3/5, 13/10)` the pushed circle is the upper strand, at
`(-3/5, 13/10)` the northern circle is. -/
theorem clasp_isCrossing : (∃ t, clasp.IsCrossing (3 / 5, 13 / 10) (0 : Fin 2) t (1 : Fin 2) t) ∧
    ∃ t, clasp.IsCrossing (-3 / 5, 13 / 10) (1 : Fin 2) t (0 : Fin 2) t := by
  obtain ⟨t, -, hc, e1, e2⟩ := TangencyPair.exists_crossing_param (fun t => cos (2 * π * t))
    (c := 3 / 5) (by norm_num)
  obtain ⟨u, -, hc', e1', e2'⟩ := TangencyPair.exists_crossing_param (fun t => cos (2 * π * t))
    (c := -3 / 5) (by norm_num)
  refine ⟨⟨t, e1, e2, ?_⟩, u, e2', e1', ?_⟩
  · change (0 : ℝ) < cos (2 * π * t)
    rw [hc]
    norm_num
  · change cos (2 * π * u) < 0
    rw [hc']
    norm_num

/-- In the clasp the upper strand at `(3/5, 13/10)` is the pushed circle only. -/
theorem clasp_over_pos {i j : Fin 2} {p q : ℝ}
    (h : clasp.IsCrossing (3 / 5, 13 / 10) i p j q) : i = 0 := by
  have key : ∀ u, (clasp.toFun (0 : Fin 2) u).1 = (3 / 5, 13 / 10) →
      (clasp.toFun (0 : Fin 2) u).2 = 3 / 5 :=
    fun u hu => congrArg Prod.fst hu
  have key' : ∀ u, (clasp.toFun (1 : Fin 2) u).2 = 0 := fun _ => rfl
  obtain ⟨h1, h2, h3⟩ := h
  match i, j, h1, h2, h3 with
  | 0, _, _, _, _ => rfl
  | 1, 0, _, h2, h3 =>
    rw [key _ h2, key'] at h3
    norm_num at h3
  | 1, 1, _, _, h3 =>
    rw [key', key'] at h3
    exact absurd h3 (lt_irrefl _)

/-- In the clasp the upper strand at `(-3/5, 13/10)` is the northern circle only. -/
theorem clasp_over_neg {i j : Fin 2} {p q : ℝ}
    (h : clasp.IsCrossing (-3 / 5, 13 / 10) i p j q) : i = 1 := by
  have key : ∀ u, (clasp.toFun (0 : Fin 2) u).1 = (-3 / 5, 13 / 10) →
      (clasp.toFun (0 : Fin 2) u).2 = -3 / 5 :=
    fun u hu => congrArg Prod.fst hu
  have key' : ∀ u, (clasp.toFun (1 : Fin 2) u).2 = 0 := fun _ => rfl
  obtain ⟨h1, h2, h3⟩ := h
  match i, j, h1, h2, h3 with
  | 1, _, _, _, _ => rfl
  | 0, 0, h1, h2, h3 =>
    rw [key _ h1, key _ h2] at h3
    exact absurd h3 (lt_irrefl _)
  | 0, 1, h1, _, h3 =>
    rw [key _ h1, key'] at h3
    norm_num at h3

/-- In the pushed pair the circle that lies higher is the upper strand at every double point of
the two circles. -/
theorem pushedPair_over {e : ℝ} {he : e ≠ 0} {x : ℝ × ℝ} {i j : Fin 2} {p q : ℝ}
    (h : (pushedPair e he).IsCrossing x i p j q) (hij : i ≠ j) :
    i = 0 ∧ 0 < e ∨ i = 1 ∧ e < 0 := by
  have h3 := h.2.2
  match i, j, hij, h3 with
  | 0, 1, _, h3 => exact Or.inl ⟨rfl, h3⟩
  | 1, 0, _, h3 => exact Or.inr ⟨rfl, h3⟩
  | 0, 0, hij, _ => exact absurd rfl hij
  | 1, 1, hij, _ => exact absurd rfl hij

/-- **Over and under matter**: the clasp, in which each circle passes over the other once, is
not isotopic to the diagram with the same picture in which one circle lies over the other. -/
theorem not_isotopic_clasp_pushedPair (e : ℝ) (he : e ≠ 0) :
    ¬ clasp.Isotopic (pushedPair e he) := fun h => by
  obtain ⟨σ, φ, -, hφ⟩ := exists_isCrossing_of_isotopic h
  obtain ⟨⟨t, ht⟩, u, hu⟩ := clasp_isCrossing
  obtain ⟨x, hx⟩ := hφ _ _ _ _ _ ht
  obtain ⟨y, hy⟩ := hφ _ _ _ _ _ hu
  have hne : σ (0 : Fin 2) ≠ σ (1 : Fin 2) := fun h01 =>
    absurd (show (0 : Fin 2) = 1 from σ.injective h01) (by decide)
  rcases pushedPair_over hx hne with ⟨h0, hpos⟩ | ⟨h0, hneg⟩
  · rcases pushedPair_over hy hne.symm with ⟨h1, -⟩ | ⟨-, hneg⟩
    · exact hne (h0.trans h1.symm)
    · exact lt_asymm hpos hneg
  · rcases pushedPair_over hy hne.symm with ⟨-, hpos⟩ | ⟨h1, -⟩
    · exact lt_asymm hpos hneg
    · exact hne (h0.trans h1.symm)

/-- Running the components backwards reverses the velocities. -/
theorem reverse_velocity (D : PlaneDiagram) (i : Fin D.n) (t : ℝ) :
    (reverse D).velocity i t = -D.velocity i (-t) :=
  deriv_comp_neg_fst D i t

/-- Running the components backwards keeps the picture. -/
theorem reverse_image (D : PlaneDiagram) : (reverse D).image = D.image := by
  ext x
  simp only [PlaneDiagram.image, mem_iUnion, mem_range]
  exact ⟨fun ⟨i, t, h⟩ => ⟨i, -t, h⟩, fun ⟨i, t, h⟩ => ⟨i, -t, by rw [← h]; simp [reverse]⟩⟩

/-- Running the components backwards keeps the upper and the lower strand of a double point. -/
theorem reverse_isCrossing (D : PlaneDiagram) (x : ℝ × ℝ) (i j : Fin D.n) (p q : ℝ) :
    (reverse D).IsCrossing x i p j q ↔ D.IsCrossing x i (-p) j (-q) :=
  Iff.rfl

/-- **Planar isotopy respects the orientation of the curves**: the round circle, which runs
counterclockwise, is not isotopic to the same circle run clockwise, although the two diagrams
have the same picture. -/
theorem not_isotopic_reverse_round (ρ z : ℝ) (hρ : 0 < ρ) :
    ¬ (round ρ z hρ).Isotopic (reverse (round ρ z hρ)) := by
  rintro ⟨h, hc, h0, hfib, σ, hσ⟩
  obtain ⟨φ, -, hper, hend⟩ := hσ (0 : Fin 1)
  exact not_isotopy_circle_reverse hρ hρ z z hc h0 (fun t y y' e => (hfib t y y').1.1 e)
    φ.continuous (by simpa using hper 0) φ.surjective fun s => congrArg Prod.fst (hend s)

/-! ### Isotopy in a disc -/

/-- A diagram is isotopic to itself in every set. -/
theorem isotopicIn_refl (D : PlaneDiagram) (K : Set (ℝ × ℝ)) : D.IsotopicIn K D :=
  ⟨fun _ => Homeomorph.refl _, continuous_snd, rfl, fun _ _ _ => rfl, Equiv.refl _,
    fun _ => ⟨Homeomorph.refl ℝ, strictMono_id, fun _ => rfl, fun _ => rfl⟩⟩

/-- Isotopy in a set is symmetric. -/
theorem isotopicIn_symm {D D' : PlaneDiagram} {K : Set (ℝ × ℝ)} (h : D.IsotopicIn K D') :
    D'.IsotopicIn K D :=
  h.symm

/-- Isotopy in a set is transitive: the two paths of homeomorphisms are composed time by time. -/
theorem isotopicIn_trans {D D' D'' : PlaneDiagram} {K : Set (ℝ × ℝ)} (h : D.IsotopicIn K D')
    (h' : D'.IsotopicIn K D'') : D.IsotopicIn K D'' := by
  obtain ⟨f, fc, f0, ff, σ, fσ⟩ := h
  obtain ⟨g, gc, g0, gf, τ, gτ⟩ := h'
  refine ⟨fun t => (f t).trans (g t), gc.comp (continuous_fst.prodMk fc), by simp only [f0, g0]; rfl,
    fun t y hy => by simp [ff t y hy, gf t y hy], σ.trans τ, fun i => ?_⟩
  obtain ⟨φ, φm, φp, φe⟩ := fσ i
  obtain ⟨ψ, ψm, ψp, ψe⟩ := gτ (σ i)
  exact ⟨φ.trans ψ, ψm.comp φm, fun s => by simp [φp, ψp], fun s => by simp [φe, ψe]⟩

/-- **Isotopy in a set respects the orientation**: when nothing moves, no diagram with a component
is isotopic to itself run backwards, although the two have the same curves in space. -/
theorem not_isotopicIn_empty_reverse (D : PlaneDiagram) (i : Fin D.n) :
    ¬ D.IsotopicIn ∅ (reverse D) := by
  rintro ⟨h, -, -, hfix, σ, hσ⟩
  obtain ⟨φ, -, hper, hφ⟩ := hσ i
  have hint : ∀ s, ∃ k : ℤ, φ s + s = k := fun s => by
    have e := hφ s
    rw [hfix 1 _ (by rw [interior_empty]; exact notMem_empty _)] at e
    obtain ⟨-, k, hk⟩ := D.eq i (σ i) s (-φ s) e
    exact ⟨-k, by push_cast; linarith⟩
  -- `φ s + s` is an integer for all `s`, yet grows by `2` over a period.
  have h1 : φ 1 = φ 0 + 1 := by simpa using hper 0
  obtain ⟨s, -, hs⟩ := intermediate_value_Icc (zero_le_one' ℝ)
    (φ.continuous.add continuous_id).continuousOn
    (show φ 0 + 1 / 2 ∈ Icc (φ 0 + 0) (φ 1 + 1) from ⟨by linarith, by linarith⟩)
  obtain ⟨k, hk⟩ := hint s
  obtain ⟨l, hl⟩ := hint 0
  have hkl : (2 * (k - l) : ℤ) = (1 : ℤ) := by
    have : (2 : ℝ) * (k - l) = 1 := by
      rw [Pi.add_apply, id_eq] at hs
      linarith
    exact_mod_cast this
  omega

/-- An isotopy in a set is an isotopy in every larger set. -/
theorem isotopicIn_mono {D D' : PlaneDiagram} {K K' : Set (ℝ × ℝ)} (hK : K ⊆ K')
    (h : D.IsotopicIn K D') : D.IsotopicIn K' D' := by
  obtain ⟨h, hc, h0, hfix, hσ⟩ := h
  exact ⟨h, hc, h0, fun t y hy => hfix t y fun hy' => hy (interior_mono hK hy'), hσ⟩

/-- **The push is an isotopy in the disc**: the two circles side by side, the southern one at a
height `e` with `|e| ≥ 1`, are carried to the pushed pair by an isotopy of space that moves
nothing off the cylinder over the open disc. -/
theorem circlePair_isotopicIn {e : ℝ} (he : 1 ≤ |e|) :
    (circlePair e).IsotopicIn TangencyPair.disc
      (pushedPair e (abs_pos.1 (zero_lt_one.trans_le he))) :=
  ⟨TangencyPair.push, TangencyPair.continuous_push, TangencyPair.push_zero,
    fun t _ hy => TangencyPair.push_of_notMem hy t, Equiv.refl _, fun i =>
      ⟨Homeomorph.refl ℝ, strictMono_id, fun _ => rfl, fun s => TangencyPair.push_one_base he i s⟩⟩

/-- **The disc is needed**: no isotopy that moves nothing at all carries the two circles to the
pushed pair, since the point `(0, 1)` of the southern circle is not on the pushed pair. -/
theorem not_isotopicIn_empty (e : ℝ) (he : e ≠ 0) :
    ¬ (circlePair e).IsotopicIn ∅ (pushedPair e he) := by
  rintro ⟨h, -, -, hfix, σ, hσ⟩
  obtain ⟨φ, -, -, hφ⟩ := hσ (0 : Fin 2)
  have e1 := hφ (1 / 4)
  rw [hfix 1 _ (by rw [interior_empty]; exact notMem_empty _)] at e1
  have e2 : (TangencyPair.south e (1 / 4)).1 = (0, 1) := by
    simp only [TangencyPair.south, show 2 * π * (1 / 4) = π / 2 by ring, cos_pi_div_two,
      sin_pi_div_two]
  exact TangencyPair.pair_fst_ne_top _ _ _ ((congrArg Prod.fst e1).symm.trans e2)

/-! ### The tangency move -/

/-- **Before the move**: the two circles side by side have no double point. -/
theorem circlePair_crossings (e : ℝ) : (circlePair e).crossings = ∅ :=
  TangencyPair.base_crossings e

/-- **After the move**: the pushed pair has the two double points `(3/5, 13/10)` and
`(-3/5, 13/10)`, and no other. -/
theorem pushedPair_crossings (e : ℝ) (he : e ≠ 0) :
    (pushedPair e he).crossings = {(3 / 5, 13 / 10), (-3 / 5, 13 / 10)} :=
  TangencyPair.pair_crossings (fun _ => rfl) fun _ _ => he

/-- **One arc passes over the other**: at both double points of the pushed pair the pushed
circle is the upper strand when it lies higher, `e > 0`. -/
theorem pushedPair_isCrossing {e : ℝ} (he : 0 < e) :
    (∃ t, (pushedPair e he.ne').IsCrossing (3 / 5, 13 / 10) (0 : Fin 2) t (1 : Fin 2) t) ∧
      ∃ t, (pushedPair e he.ne').IsCrossing (-3 / 5, 13 / 10) (0 : Fin 2) t (1 : Fin 2) t := by
  obtain ⟨t, -, -, e1, e2⟩ := TangencyPair.exists_crossing_param (fun _ => e) (c := 3 / 5)
    (by norm_num)
  obtain ⟨u, -, -, e1', e2'⟩ := TangencyPair.exists_crossing_param (fun _ => e) (c := -3 / 5)
    (by norm_num)
  exact ⟨⟨t, e1, e2, he⟩, u, e1', e2', he⟩

/-- When the pushed circle lies lower, `e < 0`, the northern circle is the upper strand at both
double points. -/
theorem pushedPair_isCrossing_of_neg {e : ℝ} (he : e < 0) :
    (∃ t, (pushedPair e he.ne).IsCrossing (3 / 5, 13 / 10) (1 : Fin 2) t (0 : Fin 2) t) ∧
      ∃ t, (pushedPair e he.ne).IsCrossing (-3 / 5, 13 / 10) (1 : Fin 2) t (0 : Fin 2) t := by
  obtain ⟨t, -, -, e1, e2⟩ := TangencyPair.exists_crossing_param (fun _ => e) (c := 3 / 5)
    (by norm_num)
  obtain ⟨u, -, -, e1', e2'⟩ := TangencyPair.exists_crossing_param (fun _ => e) (c := -3 / 5)
    (by norm_num)
  exact ⟨⟨t, e2, e1, he⟩, u, e2', e1', he⟩

/-- **The tangency move**: pushing the southern circle across the northern one inside the round
disc, over it (`e = 1`) or under it (`e = -1`), is a tangency move, from a diagram without
double points to a diagram with two. -/
theorem circlePair_isTangencyMove {e : ℝ} (he : 1 ≤ |e|) :
    (circlePair e).IsTangencyMove TangencyPair.disc
      (pushedPair e (abs_pos.1 (zero_lt_one.trans_le he))) :=
  ⟨TangencyPair.isClosedDisc_disc, circlePair_isotopicIn he,
    by rw [circlePair_crossings, empty_inter], TangencyPair.base_rim_ncard e,
    TangencyPair.base_ncomp e,
    TangencyPair.pair_crossings_inter_ncard (fun _ => rfl)
      fun _ _ => abs_pos.1 (zero_lt_one.trans_le he),
    TangencyPair.pair_isConnected fun _ => rfl, id, fun _ => 0, fun _ => 1 / 2,
    TangencyPair.base_image_inter e,
    fun k => ⟨by norm_num, TangencyPair.base_injOn e k, fun _ ht =>
      TangencyPair.base_mem_interior e k ht⟩,
    TangencyPair.base_arcs_disjoint e, TangencyPair.base_rim e⟩

/-- No diagram is moved to itself by a tangency move. -/
theorem not_isTangencyMove_self (D : PlaneDiagram) (K : Set (ℝ × ℝ)) : ¬ D.IsTangencyMove K D :=
  fun h => by
    have h2 := h.2.2.2.2.2.1
    rw [h.2.2.1, ncard_empty] at h2
    exact absurd h2 (by norm_num)

/-- **The move has a direction**: the pushed pair is not moved back to the two circles side by
side by a tangency move in the disc; the move adds the two double points. -/
theorem not_isTangencyMove_pushedPair (e : ℝ) (he : e ≠ 0) :
    ¬ (pushedPair e he).IsTangencyMove TangencyPair.disc (circlePair e) := fun h => by
  have h2 := h.2.2.2.2.2.1
  rw [circlePair_crossings, empty_inter, ncard_empty] at h2
  exact absurd h2 (by norm_num)

/-- **No clasp**: the two circles side by side are not moved to the clasp by a tangency move in
the disc, although the clasp has the picture of the pushed pair: in a tangency move one arc
passes over the other at both new double points. -/
theorem not_isTangencyMove_clasp (e : ℝ) :
    ¬ (circlePair e).IsTangencyMove TangencyPair.disc clasp := fun h => by
  obtain ⟨-, -, c, a, b, -, -, -, hover⟩ := isTangencyMove_crossings h
  have hcr : clasp.crossings = {(3 / 5, 13 / 10), (-3 / 5, 13 / 10)} :=
    TangencyPair.pair_crossings cos_angle_periodic cos_angle_ne_zero
  have hmem : ∀ x ∈ ({(3 / 5, 13 / 10), (-3 / 5, 13 / 10)} : Set (ℝ × ℝ)),
      x ∈ clasp.crossings ∩ TangencyPair.disc := by
    rintro x (rfl | rfl) <;> refine ⟨by rw [hcr]; simp, ?_⟩ <;>
      simp only [TangencyPair.disc, mem_ofPred_eq] <;> norm_num
  obtain ⟨p, -, q, -, h1⟩ := hover _ (hmem _ (Or.inl rfl))
  obtain ⟨p', -, q', -, h2⟩ := hover _ (hmem _ (Or.inr rfl))
  exact absurd ((clasp_over_pos h1).symm.trans (clasp_over_neg h2)) (by decide)

/-- **A tangency move adds two double points**: if the first diagram has `n - 2` of them, the
second has `n`. -/
theorem card_crossingFinset_of_isTangencyMove {D D₁ : PlaneDiagram} {K : Set (ℝ × ℝ)}
    (h : D.IsTangencyMove K D₁) : D₁.crossingFinset.card = D.crossingFinset.card + 2 :=
  isTangencyMove_card_crossingFinset h

/-- **The old double points stay**: the double points of the second diagram off the disc are
the double points of the first. -/
theorem crossings_diff_of_isTangencyMove {D D₁ : PlaneDiagram} {K : Set (ℝ × ℝ)}
    (h : D.IsTangencyMove K D₁) : D₁.crossings \ K = D.crossings := by
  have hiff := fun x => mem_crossings_iff_of_isotopicIn (D := D) (D₁ := D₁) h.2.1 (x := x)
  ext x
  constructor
  · rintro ⟨hx, hK⟩
    exact (hiff x fun hi => hK (interior_subset hi)).2 hx
  · intro hx
    have hK : x ∉ K := fun hK => eq_empty_iff_forall_notMem.1 h.2.2.1 x ⟨hx, hK⟩
    exact ⟨(hiff x fun hi => hK (interior_subset hi)).1 hx, hK⟩

/-- **One arc passes entirely over the other**: in a tangency move one component of the second
diagram is the upper strand, and one the lower strand, at both new double points. -/
theorem exists_isCrossing_of_isTangencyMove {D D₁ : PlaneDiagram} {K : Set (ℝ × ℝ)}
    (h : D.IsTangencyMove K D₁) :
    ∃ i j, ∀ x ∈ D₁.crossings ∩ K, ∃ p q, D₁.IsCrossing x i p j q := by
  obtain ⟨-, -, c, a, b, -, -, -, hover⟩ := isTangencyMove_crossings h
  refine ⟨c 1, c 0, fun x hx => ?_⟩
  obtain ⟨p, -, q, -, hpq⟩ := hover x hx
  exact ⟨p, q, hpq⟩

/-- A tangency move keeps the number of components. -/
theorem n_eq_of_isTangencyMove {D D₁ : PlaneDiagram} {K : Set (ℝ × ℝ)}
    (h : D.IsTangencyMove K D₁) : D.n = D₁.n := by
  obtain ⟨-, ⟨-, -, -, -, σ, -⟩, -⟩ := h
  exact Fin.equiv_iff_eq.1 ⟨σ⟩

/-- **A tangency move is not a planar isotopy**: it changes the number of double points. -/
theorem not_isotopic_of_isTangencyMove {D D₁ : PlaneDiagram} {K : Set (ℝ × ℝ)}
    (h : D.IsTangencyMove K D₁) : ¬ D.Isotopic D₁ := fun hi => by
  have e := ncard_crossings_eq_of_isotopic hi
  rw [isTangencyMove_ncard_crossings h] at e
  omega

/-! ### Leaving a disc along a leg -/

/-- **Forwards along the unit circle** from the point `(1, 0)`, the leg leaves the square with
centre `(1, 0)` and half side `1` at the point `(0, 1)`. -/
theorem round_legExit_forward :
    (round 1 0 one_pos).LegExit (Metric.closedBall ((1 : ℝ), (0 : ℝ)) 1) (0 : Fin 1) 0 1 (0, 1) := by
  refine ⟨1 / 4, by norm_num, ?_, ?_, fun δ hδ => ?_⟩
  · show (circle 1 0 (0 + ((1 : SignType) : ℝ) * (1 / 4))).1 = (0, 1)
    rw [SignType.coe_one, one_mul, zero_add, circle_quarter]
  · rw [interior_closedBall _ one_ne_zero, Metric.mem_ball, Prod.dist_eq]
    norm_num
  · show (circle 1 0 (0 + ((1 : SignType) : ℝ) * δ)).1 ∈ interior _
    rw [interior_closedBall _ one_ne_zero, SignType.coe_one, one_mul, zero_add]
    exact circle_mem_ball (abs_lt.2 ⟨by linarith [hδ.1], hδ.2⟩) 0

/-- **Backwards along the unit circle** from the point `(1, 0)`, the leg leaves the same square
at the point `(0, -1)`. -/
theorem round_legExit_backward :
    (round 1 0 one_pos).LegExit (Metric.closedBall ((1 : ℝ), (0 : ℝ)) 1) (0 : Fin 1) 0 (-1)
      (0, -1) := by
  refine ⟨1 / 4, by norm_num, ?_, ?_, fun δ hδ => ?_⟩
  · show (circle 1 0 (0 + ((-1 : SignType) : ℝ) * (1 / 4))).1 = (0, -1)
    rw [SignType.coe_neg_one, neg_one_mul, zero_add, circle_neg_quarter]
  · rw [interior_closedBall _ one_ne_zero, Metric.mem_ball, Prod.dist_eq]
    norm_num
  · show (circle 1 0 (0 + ((-1 : SignType) : ℝ) * δ)).1 ∈ interior _
    rw [interior_closedBall _ one_ne_zero, SignType.coe_neg_one, neg_one_mul, zero_add]
    exact circle_mem_ball (by rw [abs_neg]; exact abs_lt.2 ⟨by linarith [hδ.1], hδ.2⟩) 0

/-- **The four legs at the crossing of the kink** leave the round disc of the models, of radius
`√369 / 25` about the crossing, at the four points `(± 12/25, ± 3/5)`: forwards and backwards
along the strand through the parameter `0`, and along the strand through the parameter `1/2`. -/
theorem kinkDiagram_legExit (c : ℝ) (hc : c ≠ 0) :
    ((kinkDiagram c hc).LegExit KinkedUnknotModel.kinkDisc (0 : Fin 1) 0 1 (12 / 25, 3 / 5) ∧
        (kinkDiagram c hc).LegExit KinkedUnknotModel.kinkDisc (0 : Fin 1) 0 (-1)
          (-(12 / 25), -(3 / 5))) ∧
      (kinkDiagram c hc).LegExit KinkedUnknotModel.kinkDisc (0 : Fin 1) (1 / 2) 1
        (12 / 25, -(3 / 5)) ∧
      (kinkDiagram c hc).LegExit KinkedUnknotModel.kinkDisc (0 : Fin 1) (1 / 2) (-1)
        (-(12 / 25), 3 / 5) := by
  have h0 : sin (2 * π * 0) = 0 := by rw [mul_zero, sin_zero]
  have h1 : sin (2 * π * (1 / 2)) = 0 := by
    rw [show 2 * π * (1 / 2) = π by ring, sin_pi]
  have key : ∀ (p : ℝ) (_ : sin (2 * π * p) = 0) (e : SignType), e = 1 ∨ e = -1 →
      (kinkDiagram c hc).LegExit KinkedUnknotModel.kinkDisc (0 : Fin 1) p e
        (KinkedUnknotModel.kinkPt (p + e * KinkedUnknotModel.exitTime)) :=
    fun p hp e he => KinkedUnknotModel.kink_legExit (c := c) (hc := hc) p hp e he
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [← KinkedUnknotModel.exit_zero_one]
    exact key 0 h0 1 (Or.inl rfl)
  · rw [← KinkedUnknotModel.exit_zero_neg]
    exact key 0 h0 (-1) (Or.inr rfl)
  · rw [← KinkedUnknotModel.exit_half_one]
    exact key (1 / 2) h1 1 (Or.inl rfl)
  · rw [← KinkedUnknotModel.exit_half_neg]
    exact key (1 / 2) h1 (-1) (Or.inr rfl)

/-- **The exit point is the first one**: a leg leaves a disc at one point only. -/
theorem legExit_unique {D : PlaneDiagram} {K : Set (ℝ × ℝ)} {i : Fin D.n} {p : ℝ} {e : SignType}
    {y y' : ℝ × ℝ} (h : D.LegExit K i p e y) (h' : D.LegExit K i p e y') : y = y' := by
  obtain ⟨δ, hδ, hy, hn, hin⟩ := h
  obtain ⟨δ', hδ', hy', hn', hin'⟩ := h'
  rcases lt_trichotomy δ δ' with hlt | rfl | hlt
  · exact absurd (hy ▸ hin' δ ⟨hδ, hlt⟩) hn
  · exact hy.symm.trans hy'
  · exact absurd (hy' ▸ hin δ' ⟨hδ', hlt⟩) hn'

/-- The exit point lies on the frontier of the disc. -/
theorem legExit_mem_frontier {D : PlaneDiagram} {K : Set (ℝ × ℝ)} {i : Fin D.n} {p : ℝ}
    {e : SignType} {y : ℝ × ℝ} (h : D.LegExit K i p e y) : y ∈ frontier K := by
  obtain ⟨δ, hδ, hy, hn, hin⟩ := h
  refine ⟨?_, hn⟩
  have hc : Continuous fun δ' : ℝ => (D.toFun i (p + e * δ')).1 :=
    continuous_fst.comp ((D.smooth i).continuous.comp (by fun_prop))
  have ht : Filter.Tendsto (fun δ' : ℝ => (D.toFun i (p + e * δ')).1) (nhdsWithin δ (Iio δ))
      (nhds y) := hy ▸ (hc.tendsto δ).mono_left nhdsWithin_le_nhds
  exact mem_closure_of_tendsto ht
    (Filter.eventually_of_mem (Ioo_mem_nhdsLT hδ) fun δ' hδ' => interior_subset (hin δ' hδ'))

/-- The exit point lies on the diagram. -/
theorem legExit_mem_image {D : PlaneDiagram} {K : Set (ℝ × ℝ)} {i : Fin D.n} {p : ℝ}
    {e : SignType} {y : ℝ × ℝ} (h : D.LegExit K i p e y) : y ∈ D.image := by
  obtain ⟨δ, -, hy, -, -⟩ := h
  exact hy ▸ toFun_mem_image D i _

/-- A leg needs a direction: with the sign `0` nothing leaves the disc. -/
theorem not_legExit_zero {D : PlaneDiagram} {K : Set (ℝ × ℝ)} {i : Fin D.n} {p : ℝ}
    {y : ℝ × ℝ} : ¬ D.LegExit K i p 0 y := by
  rintro ⟨δ, hδ, hy, hn, hin⟩
  have h := hin (δ / 2) ⟨by linarith, by linarith⟩
  simp only [SignType.coe_zero, zero_mul, add_zero] at h hy
  exact hn (hy ▸ h)


/-! ### Smoothness -/

/-- The components are smooth curves in space. -/
theorem contDiff_toFun (D : PlaneDiagram) (i : Fin D.n) : ContDiff ℝ ∞ (D.toFun i) :=
  D.smooth i

/-! ### Closed components -/

/-- The components are closed: after a whole number of periods one is at the same point. -/
theorem toFun_add_intCast (D : PlaneDiagram) (i : Fin D.n) (t : ℝ) (k : ℤ) :
    D.toFun i (t + k) = D.toFun i t := by
  have hper := (D.periodic i).int_mul k
  rw [mul_one] at hper
  exact hper t

/-! ### Disjoint components -/

/-- Different components do not meet in space. -/
theorem disjoint_range_toFun (D : PlaneDiagram) {i j : Fin D.n} (h : i ≠ j) :
    Disjoint (range (D.toFun i)) (range (D.toFun j)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
  exact h (D.eq j i t s ht).1.symm

/-! ### Signed crossings -/

/-- The kink whose strand through the parameter `0` is the upper one has a left-handed crossing
and no right-handed one. -/
theorem kinkDiagram_numNeg {c : ℝ} (hc : 0 < c) :
    (kinkDiagram c hc.ne').numNeg = 1 ∧ (kinkDiagram c hc.ne').numPos = 0 := by
  classical
  have hsign : ∀ ε : SignType, (kinkDiagram c hc.ne').HasSign (0, 0) ε ↔ ε = -1 := by
    intro ε
    refine Iff.trans ?_ ((KinkedUnknotModel.kinkDiagram_hasSign_iff c hc.ne' ε).trans
      (by rw [sign_pos hc]))
    exact Iff.rfl
  unfold PlaneDiagram.numNeg PlaneDiagram.numPos
  rw [kinkDiagram_crossingFinset, Finset.filter_singleton, Finset.filter_singleton,
    if_pos ((hsign _).2 rfl), if_neg (fun h => absurd ((hsign _).1 h) (by decide))]
  exact ⟨rfl, rfl⟩

/-! ### Curl moves -/

/-- A circle is curled by a half turn of its upper part: a curl move of sign `1`. -/
theorem plain_isCurlMove_curled :
    HalfTurnCurl.plain.IsCurlMove 1 HalfTurnCurl.disc HalfTurnCurl.curled :=
  HalfTurnCurl.plain_isCurlMove

/-- Curl moves exist. -/
theorem exists_isCurlMove : ∃ D K D₁, PlaneDiagram.IsCurlMove D 1 K D₁ :=
  ⟨_, _, _, plain_isCurlMove_curled⟩

/-- No diagram is a curl move of itself. -/
theorem not_isCurlMove_self (D : PlaneDiagram) (ε : SignType) (K : Set (ℝ × ℝ)) :
    ¬ D.IsCurlMove ε K D := by
  rintro ⟨-, -, h0, -, -, -, x, hx, -⟩
  rw [h0] at hx
  exact (singleton_ne_empty x) hx.symm

/-- A curl move keeps the number of components and makes one double point in a disc where
there was none. -/
theorem ncard_crossings_inter_of_isCurlMove {D D₁ : PlaneDiagram} {ε : SignType}
    {K : Set (ℝ × ℝ)} (h : D.IsCurlMove ε K D₁) :
    D.n = D₁.n ∧ (D.crossings ∩ K).ncard = 0 ∧ (D₁.crossings ∩ K).ncard = 1 := by
  obtain ⟨-, ⟨-, -, -, -, σ, -⟩, h0, -, -, -, x, hx, -⟩ := h
  exact ⟨by simpa using Fintype.card_congr σ, by rw [h0, ncard_empty], by rw [hx, ncard_singleton]⟩

/-- In the curl just made, the new crossing is not left-handed. -/
theorem not_plain_isCurlMove_neg :
    ¬ HalfTurnCurl.plain.IsCurlMove (-1) HalfTurnCurl.disc HalfTurnCurl.curled := by
  rintro ⟨-, -, -, -, -, -, x, hx, ⟨i, p, j, q, hc, he⟩, -⟩
  have hxm : x ∈ HalfTurnCurl.curled.crossings := (hx.symm.subset (mem_singleton x)).1
  rw [HalfTurnCurl.curled_crossings.1, mem_singleton_iff] at hxm
  subst hxm
  obtain ⟨i', p', j', q', hc', he'⟩ := HalfTurnCurl.curled_crossings.2
  obtain ⟨e1, e2⟩ := isCrossing_unique hc hc'
  obtain ⟨rfl, k, hk⟩ := HalfTurnCurl.curled.eq _ _ _ _ e1
  obtain ⟨rfl, l, hl⟩ := HalfTurnCurl.curled.eq _ _ _ _ e2
  have hv : ∀ (i : Fin HalfTurnCurl.curled.n) (t : ℝ) (k : ℤ),
      HalfTurnCurl.curled.velocity i (t + k) = HalfTurnCurl.curled.velocity i t := fun i t k => by
    simpa using (show Function.Periodic (HalfTurnCurl.curled.velocity i) 1 from
      velocity_add_one _ i).int_mul k t
  rw [hk, hl, PlaneDiagram.crossingSign, hv, hv] at he'
  rw [PlaneDiagram.crossingSign, he'] at he
  exact absurd he (by decide)

/-! ### Triangle moves -/

/-- Turning the top circle inside the unit disc is a triangle move. -/
theorem flipBase_isTriangleMove :
    TrianglePair.flipBase.IsTriangleMove TrianglePair.flipDisc TrianglePair.flipMoved := by
  have hend : ∀ (k : Fin 3) (t : ℝ), (TrianglePair.flipFun k t).1 ∈ frontier TrianglePair.flipDisc →
      (TrianglePair.flipFun k t).1 = (TrianglePair.movedFun k t).1 := fun k t h =>
    TrianglePair.twist_end_eq (D := TrianglePair.flipBase) (D' := TrianglePair.flipMoved)
      (i := k) (j := k) (s := TrianglePair.turnAngle) (fun _ => rfl) h
  refine ⟨TrianglePair.isClosedDisc_flipDisc, Or.inl TrianglePair.flipBase_isotopicIn,
    TrianglePair.flipBase_isTriangleIn, TrianglePair.flipMoved_isTriangleIn, id,
    TrianglePair.flipA, TrianglePair.flipB, id, TrianglePair.flipA, TrianglePair.flipB,
    TrianglePair.flipBase_hasLayersIn, TrianglePair.flipMoved_hasLayersIn, fun k =>
    ⟨hend k _ (TrianglePair.flipBase_isArcIn' k).2.2.1,
      hend k _ (TrianglePair.flipBase_isArcIn' k).2.2.2.1,
      fun l m hkl hkm hlm p hp q hq p' hp' q' hq' e1 e2 e3 e4 => ?_⟩⟩
  obtain ⟨u1, hu1, f1⟩ := e1
  obtain ⟨u2, hu2, f2⟩ := e2
  obtain ⟨u3, hu3, f3⟩ := e3
  obtain ⟨u4, hu4, f4⟩ := e4
  exact TrianglePair.flip_reversed k l m hkl hkm hlm p hp q hq p' hp' q' hq'
    ⟨u1, hu1, f1.symm⟩ ⟨u2, hu2, f2.symm⟩ ⟨u3, hu3, f3.symm⟩ ⟨u4, hu4, f4.symm⟩

/-- Layers of the triangle: the circle at the height `k` is the layer `k`, and no layer passes
under a lower one. -/
theorem flipBase_layers :
    TrianglePair.flipBase.IsTriangleIn TrianglePair.flipDisc ∧
      TrianglePair.flipBase.HasLayersIn TrianglePair.flipDisc (m := 3) id
        TrianglePair.flipA TrianglePair.flipB ∧
      ∀ k l : Fin 3, ∀ x p q, k < l → ¬ TrianglePair.flipBase.IsCrossing x k p l q :=
  ⟨TrianglePair.flipBase_isTriangleIn, TrianglePair.flipBase_hasLayersIn,
    fun k l _ _ _ hkl h => lt_asymm (show ((l : ℕ) : ℝ) < (k : ℕ) from h.2.2)
      (by exact_mod_cast hkl)⟩

/-- There are triangles of layered arcs in which a higher layer is never under a lower one. -/
theorem exists_layered_triangle :
    ∃ (D : PlaneDiagram) (K : Set (ℝ × ℝ)) (c : Fin 3 → Fin D.n) (a b : Fin 3 → ℝ),
      D.IsTriangleIn K ∧ D.HasLayersIn K c a b ∧
        ∀ k l x p q, k < l → ¬ D.IsCrossing x (c k) p (c l) q :=
  ⟨TrianglePair.flipBase, _, _, _, _, flipBase_layers⟩

/-- A triangle is not moved to itself, as each arc would have to meet the others in the
opposite order. -/
theorem not_flipBase_isTriangleMove_self :
    ¬ TrianglePair.flipBase.IsTriangleMove TrianglePair.flipDisc TrianglePair.flipBase := by
  rintro ⟨-, -, -, -, c, a, b, c', a', b', h, h', hk⟩
  have hper : ∀ (i : Fin 3) (t : ℝ) (n : ℤ),
      TrianglePair.flipFun i (t + n) = TrianglePair.flipFun i t := fun i t n =>
    TrianglePair.toFun_add_int TrianglePair.flipBase i n t
  have hcc : ∀ k, c' k = c k := fun k => by
    obtain ⟨n, hn, -⟩ := TrianglePair.flipBase_arc_shift (h.1 k)
    obtain ⟨n', hn', -⟩ := TrianglePair.flipBase_arc_shift (h'.1 k)
    have e : (TrianglePair.flipFun (c k) (a k)).1 = (TrianglePair.flipFun (c' k) (a' k)).1 :=
      (hk k).1
    rw [hn, hn'] at e
    exact (congrArg Prod.fst (TrianglePair.flipEnd_injective
      (a₁ := (c k, false)) (a₂ := (c' k, false))
      ((congrArg Prod.fst (hper (c k) (TrianglePair.flipA (c k)) n)).symm.trans
        (e.trans (congrArg Prod.fst (hper (c' k) (TrianglePair.flipA (c' k)) n')))))).symm
  have hs := Finite.injective_iff_surjective.1 (TrianglePair.flipBase_layer_injective h)
  obtain ⟨k, hk0⟩ := hs (0 : Fin 3)
  obtain ⟨l, hl1⟩ := hs (1 : Fin 3)
  obtain ⟨m, hm2⟩ := hs (2 : Fin 3)
  have hkl : k ≠ l := fun e => absurd (hk0.symm.trans ((congrArg c e).trans hl1)) (by decide)
  have hkm : k ≠ m := fun e => absurd (hk0.symm.trans ((congrArg c e).trans hm2)) (by decide)
  have hlm : l ≠ m := fun e => absurd (hl1.symm.trans ((congrArg c e).trans hm2)) (by decide)
  obtain ⟨s, hs0, u, hu, es, eu⟩ :=
    TrianglePair.flip_meet_params (show (0 : Fin 3) ≠ 1 by decide)
  obtain ⟨s', hs0', u', hu', es', eu'⟩ :=
    TrianglePair.flip_meet_params (show (0 : Fin 3) ≠ 2 by decide)
  obtain ⟨n, ha, hb⟩ := TrianglePair.flipBase_arc_shift (h.1 k)
  obtain ⟨n', ha', hb'⟩ := TrianglePair.flipBase_arc_shift (h'.1 k)
  rw [hcc] at ha' hb'
  rw [hk0] at ha hb ha' hb'
  have mem : ∀ (i : Fin 3) (w : ℝ), w ∈ Icc (TrianglePair.flipA i) (TrianglePair.flipB i) →
      ∀ (A B : ℝ) (z : ℤ), A = TrianglePair.flipA i + z → B = TrianglePair.flipB i + z →
        w + (z : ℝ) ∈ Icc A B := fun i w hw A B z hA hB =>
    ⟨by rw [hA]; linarith [hw.1], by rw [hB]; linarith [hw.2]⟩
  have img : ∀ (j : Fin 3) (i : Fin 3) (w : ℝ), c j = i →
      w ∈ Icc (TrianglePair.flipA i) (TrianglePair.flipB i) →
      (TrianglePair.flipFun i w).1 ∈
          (fun t => (TrianglePair.flipBase.toFun (c j) t).1) '' Icc (a j) (b j) ∧
        (TrianglePair.flipFun i w).1 ∈
          (fun t => (TrianglePair.flipBase.toFun (c' j) t).1) '' Icc (a' j) (b' j) := by
    intro j i w hj hw
    obtain ⟨z, hA, hB⟩ := TrianglePair.flipBase_arc_shift (h.1 j)
    obtain ⟨z', hA', hB'⟩ := TrianglePair.flipBase_arc_shift (h'.1 j)
    rw [hcc] at hA' hB' ⊢
    rw [hj] at hA hB hA' hB' ⊢
    exact ⟨⟨w + z, mem i w hw _ _ z hA hB, congrArg Prod.fst (hper i w z)⟩,
      ⟨w + z', mem i w hw _ _ z' hA' hB', congrArg Prod.fst (hper i w z')⟩⟩
  have key := (hk k).2.2 l m hkl hkm hlm (s + n) (mem 0 s hs0 _ _ n ha hb)
    (s' + n) (mem 0 s' hs0' _ _ n ha hb) (s + n') (mem 0 s hs0 _ _ n' ha' hb')
    (s' + n') (mem 0 s' hs0' _ _ n' ha' hb')
  rw [hk0, hcc k, hk0] at key
  have fp : ∀ (w : ℝ) (z : ℤ), (TrianglePair.flipBase.toFun (0 : Fin 3) (w + z)).1 =
      (TrianglePair.flipFun 0 w).1 := fun w z => congrArg Prod.fst (hper 0 w z)
  rw [fp, fp, fp, fp, es, es'] at key
  have key' := key (eu ▸ (img l 1 u hl1 hu).1) (eu' ▸ (img m 2 u' hm2 hu').1)
    (eu ▸ (img l 1 u hl1 hu).2) (eu' ▸ (img m 2 u' hm2 hu').2)
  have hss : s = s' := by
    rcases lt_trichotomy s s' with hlt | heq | hgt
    · have := key'.1 (by linarith)
      linarith
    · exact heq
    · have := key'.2 (by linarith)
      linarith
  subst hss
  have h2 : TrianglePair.OnCirc (TrianglePair.flipC 2) (TrianglePair.flipMeet 0 1) := by
    rw [← es, es']
    exact (TrianglePair.flipMeet_spec (show (0 : Fin 3) ≠ 2 by decide)).2.1
  exact absurd (TrianglePair.flip_onCirc_meet (show (0 : Fin 3) ≠ 1 by decide) h2) (by decide)

/-- There is a triangle whose layers meet pairwise once and that no triangle move takes to
itself. -/
theorem exists_triangle_not_move_self :
    ∃ (D : PlaneDiagram) (K : Set (ℝ × ℝ)) (c : Fin 3 → Fin D.n) (a b : Fin 3 → ℝ),
      CurveDiagram.IsClosedDisc (ℝ × ℝ) K ∧ D.IsTriangleIn K ∧ D.HasLayersIn K c a b ∧
        (∀ k l, k ≠ l → ((fun t => (D.toFun (c k) t).1) '' Icc (a k) (b k) ∩
          (fun t => (D.toFun (c l) t).1) '' Icc (a l) (b l)).Subsingleton) ∧
        ¬ D.IsTriangleMove K D :=
  ⟨TrianglePair.flipBase, _, id, TrianglePair.flipA, TrianglePair.flipB,
    TrianglePair.isClosedDisc_flipDisc, flipBase_layers.1, flipBase_layers.2.1,
    fun k l hkl => by
      show (TrianglePair.flipArc k ∩ TrianglePair.flipArc l).Subsingleton
      rw [TrianglePair.flipArc_inter hkl]
      exact subsingleton_singleton,
    not_flipBase_isTriangleMove_self⟩

/-! ### Reidemeister moves -/

/-- Each of the three examples is a Reidemeister move, in either direction. -/
theorem reidemeisterMove_examples :
    HalfTurnCurl.plain.ReidemeisterMove HalfTurnCurl.curled ∧
      HalfTurnCurl.curled.ReidemeisterMove HalfTurnCurl.plain ∧
      (circlePair 1).ReidemeisterMove (pushedPair 1 one_ne_zero) ∧
      (pushedPair 1 one_ne_zero).ReidemeisterMove (circlePair 1) ∧
      TrianglePair.flipBase.ReidemeisterMove TrianglePair.flipMoved := by
  have ht := circlePair_isTangencyMove (e := 1) (by norm_num)
  refine ⟨⟨HalfTurnCurl.disc, Or.inl plain_isCurlMove_curled⟩,
    ⟨HalfTurnCurl.disc, Or.inr (Or.inl plain_isCurlMove_curled)⟩,
    ⟨TangencyPair.disc, ?_⟩, ⟨TangencyPair.disc, ?_⟩, ⟨TrianglePair.flipDisc, ?_⟩⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ht))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ht)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr flipBase_isTriangleMove)))))

/-- A Reidemeister move keeps the number of components. -/
theorem n_eq_of_reidemeisterMove {D D' : PlaneDiagram} (h : D.ReidemeisterMove D') :
    D.n = D'.n := by
  have hI : ∀ {A B : PlaneDiagram} {K : Set (ℝ × ℝ)}, A.IsotopicIn K B → A.n = B.n :=
    fun ⟨_, _, _, _, σ, _⟩ => by simpa using Fintype.card_congr σ
  obtain ⟨K, h | h | h | h | h | h | h⟩ := h
  exacts [hI h.2.1, (hI h.2.1).symm, hI h.2.1, (hI h.2.1).symm, hI h.2.1, (hI h.2.1).symm,
    h.2.1.elim hI fun h' => (hI h').symm]

/-- A Reidemeister move does not change the link: the two links are isotopic by an isotopy of
space that moves nothing off the cylinder over some closed disc. -/
theorem exists_isotopicIn_of_reidemeisterMove {D D' : PlaneDiagram} (h : D.ReidemeisterMove D') :
    ∃ K, CurveDiagram.IsClosedDisc (ℝ × ℝ) K ∧ (D.IsotopicIn K D' ∨ D'.IsotopicIn K D) := by
  obtain ⟨K, h | h | h | h | h | h | h⟩ := h
  exacts [⟨K, h.1, .inl h.2.1⟩, ⟨K, h.1, .inr h.2.1⟩, ⟨K, h.1, .inl h.2.1⟩, ⟨K, h.1, .inr h.2.1⟩,
    ⟨K, h.1, .inl h.2.1⟩, ⟨K, h.1, .inr h.2.1⟩, ⟨K, h.1, h.2.1⟩]

/-- The empty link is no Reidemeister move away from a circle. -/
theorem not_reidemeisterMove_empty_round :
    ¬ emptyDiagram.ReidemeisterMove (round 1 0 one_pos) :=
  fun h => absurd (n_eq_of_reidemeisterMove h) (show (0 : ℕ) ≠ 1 by decide)

/-- The tangency is undone by a Reidemeister move: from the pushed pair back to the two circles
side by side. -/
theorem pushedPair_reidemeisterMove :
    (pushedPair 1 one_ne_zero).ReidemeisterMove (circlePair 1) :=
  reidemeisterMove_examples.2.2.2.1

/-- **No diagram without crossings is one move away from itself**, although the component counts
agree: each move makes or removes double points, or needs three of them. -/
theorem not_reidemeisterMove_self (D : PlaneDiagram) (hD : D.crossings = ∅) :
    ¬ D.ReidemeisterMove D := by
  rintro ⟨K, h | h | h | h | h | h | ⟨-, -, ⟨_, _, _, -, h, -⟩, -⟩⟩
  · exact not_isCurlMove_self D _ K h
  · exact not_isCurlMove_self D _ K h
  · exact not_isCurlMove_self D _ K h
  · exact not_isCurlMove_self D _ K h
  · exact not_isTangencyMove_self D K h
  · exact not_isTangencyMove_self D K h
  · rw [hD, empty_inter, ncard_empty] at h
    exact absurd h (by norm_num)

/-- A curl or tangency move gives Reidemeister moves in both directions. -/
theorem reidemeisterMove_of_curl_or_tangency {D D' : PlaneDiagram} {K : Set (ℝ × ℝ)}
    {ε : SignType} (hε : ε = 1 ∨ ε = -1)
    (h : D.IsCurlMove ε K D' ∨ D.IsTangencyMove K D') :
    D.ReidemeisterMove D' ∧ D'.ReidemeisterMove D := by
  rcases h with h | h
  · rcases hε with rfl | rfl
    · exact ⟨⟨K, Or.inl h⟩, ⟨K, Or.inr (Or.inl h)⟩⟩
    · exact ⟨⟨K, Or.inr (Or.inr (Or.inl h))⟩, ⟨K, Or.inr (Or.inr (Or.inr (Or.inl h)))⟩⟩
  · exact ⟨⟨K, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))⟩,
      ⟨K, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))⟩⟩

/-! ### Smoothings and the state sum -/

/-- A diagram without double points is its only resolution. -/
theorem isResolution_iff_of_no_crossing (D : PlaneDiagram) (h : D.crossings = ∅)
    (C : Set (ℝ × ℝ)) : D.IsResolution ∅ C ↔ C = D.image :=
  CableModels.isResolution_of_crossings_eq_empty D h C

/-- The empty set is no resolution of the round circle. -/
theorem not_isResolution_round_empty : ¬ (round 1 0 one_pos).IsResolution ∅ ∅ := by
  rw [isResolution_iff_of_no_crossing _ (round_crossings 1 0 one_pos).2]
  intro h
  exact (h ▸ toFun_mem_image (round 1 0 one_pos) (0 : Fin 1) 0 : _ ∈ (∅ : Set (ℝ × ℝ)))

/-- Both smoothings of the crossing of the negative kink exist. -/
theorem negKink_exists_isResolution {L : Finset (ℝ × ℝ)}
    (hL : ↑L ⊆ KinkedUnknotModel.negKink.crossings) :
    ∃ C, KinkedUnknotModel.negKink.IsResolution L C :=
  KinkedUnknotModel.kinkDiagram_exists_isResolution_of_pos one_pos hL

/-- A diagram with a crossing may have resolutions. -/
theorem exists_isResolution_crossing :
    ∃ (D : PlaneDiagram) (C : Set (ℝ × ℝ)), D.IsResolution ∅ C ∧ D.crossings.Nonempty := by
  obtain ⟨C, hC⟩ := negKink_exists_isResolution (L := ∅) (by simp)
  exact ⟨_, C, hC, ⟨(0, 0), by rw [KinkedUnknotModel.negKink,
    KinkedUnknotModel.kinkDiagram_crossings]; rfl⟩⟩

/-- The round circle has one circle; the kinks have one and two, in opposite states. -/
theorem numCircles_values :
    (round 1 0 one_pos).numCircles ∅ = 1 ∧
      KinkedUnknotModel.negKink.numCircles ∅ = 1 ∧
      KinkedUnknotModel.negKink.numCircles {((0 : ℝ), (0 : ℝ))} = 2 ∧
      KinkedUnknotModel.posKink.numCircles ∅ = 2 ∧
      KinkedUnknotModel.posKink.numCircles {((0 : ℝ), (0 : ℝ))} = 1 := by
  refine ⟨?_, KinkedUnknotModel.negKink_numCircles.1, KinkedUnknotModel.negKink_numCircles.2,
    KinkedUnknotModel.posKink_numCircles.1, KinkedUnknotModel.posKink_numCircles.2⟩
  rw [CableModels.numCircles_of_crossings_eq_empty _ (round_crossings 1 0 one_pos).2]
  refine KinkedUnknotModel.ncomp_eq_one_of_isConnected ?_
  rw [show (round 1 0 one_pos).image = range fun t => (circle 1 0 t).1 from
    iUnion_const (ι := Fin 1) (range fun t => (circle 1 0 t).1)]
  exact isConnected_range (continuous_fst.comp (contDiff_circle 1 0).continuous)

open LaurentPolynomial in
/-- The correcting monomial undoes what a curl of either sign does to the state sum. -/
theorem jonesFactor_curl (p n : ℕ) :
    jonesFactor p (n + 1) * -T 2 = jonesFactor p n ∧
      jonesFactor (p + 1) n * T (-1) = jonesFactor p n := by
  simp only [jonesFactor, pow_succ, Nat.cast_add, Nat.cast_one]
  constructor
  · rw [mul_neg_one, neg_mul, neg_mul_neg, mul_assoc, ← T_add]
    ring_nf
  · rw [mul_assoc, ← T_add]
    ring_nf

open LaurentPolynomial in
/-- The empty link has the value `1`, and the round circle `q + q⁻¹`. -/
theorem unnormalizedJones_round_empty :
    emptyDiagram.unnormalizedJones = 1 ∧
      (round 1 0 one_pos).unnormalizedJones = T 1 + T (-1) := by
  have h : ∀ D : PlaneDiagram, D.crossings = ∅ →
      D.unnormalizedJones = (T 1 + T (-1)) ^ D.numCircles ∅ := fun D hD => by
    have he := CableModels.crossingFinset_eq_empty D hD
    simp [unnormalizedJones, bracket, jonesFactor, numPos, numNeg, he]
  have hE : emptyDiagram.crossings = ∅ :=
    eq_empty_iff_forall_notMem.2 fun _ ⟨i, _⟩ => Fin.elim0 i
  refine ⟨?_, ?_⟩
  · have : IsEmpty (ConnectedComponents (∅ : Set (ℝ × ℝ))) :=
      ⟨fun c => by obtain ⟨x, -⟩ := ConnectedComponents.surjective_coe c; exact x.2⟩
    rw [h _ hE, CableModels.numCircles_of_crossings_eq_empty _ hE, emptyDiagram_image]
    simp [CurveDiagram.ncomp]
  · rw [h _ (round_crossings 1 0 one_pos).2, numCircles_values.1, pow_one]

open LaurentPolynomial in
/-- Both kinks have the value of the round circle. -/
theorem unnormalizedJones_kinks :
    KinkedUnknotModel.negKink.unnormalizedJones = T 1 + T (-1) ∧
      KinkedUnknotModel.posKink.unnormalizedJones = T 1 + T (-1) := by
  have hf : ∀ c hc, (KinkedUnknotModel.kinkDiagram c hc).bracket =
      (T 1 + T (-1)) ^ (KinkedUnknotModel.kinkDiagram c hc).numCircles ∅ +
        -T 1 * (T 1 + T (-1)) ^
          (KinkedUnknotModel.kinkDiagram c hc).numCircles {((0 : ℝ), (0 : ℝ))} := fun c hc => by
    rw [bracket, KinkedUnknotModel.kinkDiagram_crossingFinset, ← Finset.insert_empty,
      Finset.sum_powerset_insert (Finset.notMem_empty _)]
    simp
  obtain ⟨-, hn0, hn1, hp0, hp1⟩ := numCircles_values
  obtain ⟨a, b⟩ := KinkedUnknotModel.negKink_numPos_numNeg
  obtain ⟨a', b'⟩ := KinkedUnknotModel.posKink_numPos_numNeg
  constructor
  · rw [unnormalizedJones, a, b]
    unfold KinkedUnknotModel.negKink at hn0 hn1 ⊢
    rw [hf, hn0, hn1]
    simp only [jonesFactor, pow_one, pow_two, mul_add, add_mul, neg_mul, mul_neg, one_mul,
      ← T_add]
    norm_num [T_zero]
    ring
  · rw [unnormalizedJones, a', b']
    unfold KinkedUnknotModel.posKink at hp0 hp1 ⊢
    rw [hf, hp0, hp1]
    simp only [jonesFactor, pow_zero, pow_one, pow_two, mul_add, add_mul, neg_mul, mul_neg,
      one_mul, ← T_add]
    norm_num [T_zero]
    ring

open LaurentPolynomial in
/-- The right-handed trefoil has the value `q + q³ + q⁵ - q⁹`. -/
theorem unnormalizedJones_posTrefoil :
    CableModelsLift.posTrefoil.unnormalizedJones = T 1 + T 3 + T 5 - T 9 := by
  have hc := CableModelsLift.posTrefoil_numCircles
  let f : ℕ → ℤ[T;T⁻¹] := fun m => (-T 1) ^ m * (T 1 + T (-1)) ^ [2, 1, 2, 3].getD m 0
  have hs : ∀ L ∈ CableModelsLift.posTrefoil.crossingFinset.powerset,
      (-T 1 : ℤ[T;T⁻¹]) ^ L.card *
          (T 1 + T (-1)) ^ CableModelsLift.posTrefoil.numCircles L = f L.card :=
    fun L hL => by rw [hc L hL]
  rw [unnormalizedJones, bracket, Finset.sum_congr rfl hs, Finset.sum_powerset_apply_card,
    CableModelsLift.posTrefoil_card, CableModelsLift.posTrefoil_numPos,
    CableModelsLift.posTrefoil_numNeg]
  have hcount : ([2, 1, 2, 3] : List ℕ).getD 0 0 = 2 ∧ ([2, 1, 2, 3] : List ℕ).getD 1 0 = 1 ∧
      ([2, 1, 2, 3] : List ℕ).getD 2 0 = 2 ∧ ([2, 1, 2, 3] : List ℕ).getD 3 0 = 3 :=
    ⟨rfl, rfl, rfl, rfl⟩
  simp only [f, jonesFactor, Finset.sum_range_succ, Finset.sum_range_zero,
    show Nat.choose 3 2 = 3 from rfl, show Nat.choose 3 1 = 3 from rfl,
    Nat.choose_self, Nat.choose_zero_right, hcount,
    nsmul_eq_mul, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]
  simp only [pow_succ, pow_zero, one_mul, zero_add, mul_add, add_mul, mul_neg, neg_mul, neg_neg,
    ← T_add]
  ring_nf
  simp only [← T_add]
  norm_num
  ring

/-! ### What the conditions exclude -/

/-- **A component is a closed curve in space**: the parameter, taken modulo the period `1`, maps
the circle homeomorphically onto it. -/
theorem nonempty_homeomorph_addCircle (D : PlaneDiagram) (i : Fin D.n) :
    Nonempty (AddCircle (1 : ℝ) ≃ₜ range (D.toFun i)) := by
  let f : AddCircle (1 : ℝ) → range (D.toFun i) := fun x =>
    ⟨(D.periodic i).lift x, by
      induction x using QuotientAddGroup.induction_on with
      | H t => exact ⟨t, ((D.periodic i).lift_coe t).symm⟩⟩
  have hf : ∀ t : ℝ, (f t : (ℝ × ℝ) × ℝ) = D.toFun i t := (D.periodic i).lift_coe
  have hcont : Continuous f := by
    refine Continuous.subtype_mk (continuous_quot_lift _ (D.smooth i).continuous) _
  have hbij : Function.Bijective f := by
    constructor
    · intro x y h
      induction x using QuotientAddGroup.induction_on with
      | H s =>
        induction y using QuotientAddGroup.induction_on with
        | H t =>
          have e : D.toFun i s = D.toFun i t := by
            rw [← hf, ← hf, h]
          obtain ⟨-, k, rfl⟩ := D.eq i i s t e
          refine QuotientAddGroup.eq.2 (AddSubgroup.mem_zmultiples_iff.2 ⟨k, ?_⟩)
          simp
    · rintro ⟨_, t, rfl⟩
      exact ⟨t, Subtype.ext (hf t)⟩
  exact ⟨hcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij)⟩

/-- **No component is vertical anywhere**: in space it never moves straight up or down. -/
theorem not_hasDerivAt_vertical (D : PlaneDiagram) (i : Fin D.n) (t c : ℝ) :
    ¬ HasDerivAt (D.toFun i) ((0, 0), c) t := fun h =>
  D.deriv_ne_zero i t ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).hasFDerivAt.comp_hasDerivAt t h).deriv

/-- The velocity does not depend on the parameter chosen for a point of the link. -/
theorem velocity_eq_of_toFun_eq (D : PlaneDiagram) {i j : Fin D.n} {s t : ℝ}
    (h : D.toFun i s = D.toFun j t) : D.velocity i s = D.velocity j t := by
  obtain ⟨rfl, k, rfl⟩ := D.eq i j s t h
  have hv : Function.Periodic (D.velocity i) 1 := velocity_add_one D i
  simpa using ((hv.int_mul k) s).symm

/-- A crossing has one sign only. -/
theorem hasSign_unique (D : PlaneDiagram) {x : ℝ × ℝ} {ε ε' : SignType} (h : D.HasSign x ε)
    (h' : D.HasSign x ε') : ε = ε' := by
  obtain ⟨i, p, j, q, hc, rfl⟩ := h
  obtain ⟨i', p', j', q', hc', rfl⟩ := h'
  obtain ⟨e1, e2⟩ := isCrossing_unique hc hc'
  rw [PlaneDiagram.crossingSign, PlaneDiagram.crossingSign, velocity_eq_of_toFun_eq D e1,
    velocity_eq_of_toFun_eq D e2]

/-- **Every crossing is right-handed or left-handed**: no two branches touch, so
`n₊ + n₋` is the number of crossings. -/
theorem numPos_add_numNeg (D : PlaneDiagram) :
    D.numPos + D.numNeg = D.crossingFinset.card := by
  classical
  have hall : ∀ x ∈ D.crossingFinset, D.HasSign x 1 ∨ D.HasSign x (-1) := by
    intro x hx
    rw [← Finset.mem_coe, coe_crossingFinset] at hx
    obtain ⟨i, p, j, q, hc⟩ := (mem_crossings_iff_exists_isCrossing D x).1 hx
    have hdet := D.transverse i j p q (hc.1.trans hc.2.1.symm)
      fun e => (ne_of_gt hc.2.2) (congrArg Prod.snd e)
    rcases lt_or_gt_of_ne hdet with h | h
    · exact Or.inr ⟨i, p, j, q, hc, sign_neg h⟩
    · exact Or.inl ⟨i, p, j, q, hc, sign_pos h⟩
  have hneg : D.crossingFinset.filter (fun x => D.HasSign x (-1)) =
      D.crossingFinset.filter (fun x => ¬ D.HasSign x 1) :=
    Finset.filter_congr fun x hx => ⟨fun h h' => absurd (hasSign_unique D h' h) (by decide),
      (hall x hx).resolve_left⟩
  unfold PlaneDiagram.numPos PlaneDiagram.numNeg
  rw [hneg]
  exact Finset.card_filter_add_card_filter_not _

/-- **At most two points of the link lie over a point of the plane.** -/
theorem ncard_over_le_two (D : PlaneDiagram) (x : ℝ × ℝ) :
    {y | ∃ i t, D.toFun i t = y ∧ y.1 = x}.encard ≤ 2 := by
  by_contra h
  have h3 : (3 : ℕ∞) ≤ {y | ∃ i t, D.toFun i t = y ∧ y.1 = x}.encard := by
    simpa [two_add_one_eq_three] using Order.add_one_le_of_lt (not_le.1 h)
  obtain ⟨S, hS, hcard⟩ := exists_subset_encard_eq h3
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := encard_eq_three.1 hcard
  obtain ⟨i, s, rfl, hs⟩ := hS (mem_insert _ _)
  obtain ⟨j, t, rfl, ht⟩ := hS (mem_insert_of_mem _ (mem_insert _ _))
  obtain ⟨k, u, rfl, hu⟩ := hS (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _)))
  rcases D.no_triple i j k s t u (hs.trans ht.symm) (hs.trans hu.symm) with e | e | e
  exacts [hab e, hac e, hbc e]

/-! ### The mirror of a curl -/

/-- The negation of the height, as a homeomorphism of space. -/
def heightFlip : ((ℝ × ℝ) × ℝ) ≃ₜ ((ℝ × ℝ) × ℝ) :=
  (Homeomorph.refl (ℝ × ℝ)).prodCongr (Homeomorph.neg ℝ)

/-- Mirror images of links isotopic inside a cylinder are isotopic inside it. -/
theorem mirrorImage_isotopicIn {D D₁ : PlaneDiagram} {K : Set (ℝ × ℝ)} (h : D.IsotopicIn K D₁) :
    D.mirrorImage.IsotopicIn K D₁.mirrorImage := by
  obtain ⟨f, hf, h0, hfix, σ, hσ⟩ := h
  refine ⟨fun t => (heightFlip.trans (f t)).trans heightFlip, ?_, ?_, ?_, σ, fun i => ?_⟩
  · exact heightFlip.continuous.comp
      (hf.comp (continuous_fst.prodMk (heightFlip.continuous.comp continuous_snd)))
  · ext y : 1
    simp [h0, heightFlip, Prod.ext_iff]
  · intro t y hy
    show heightFlip (f t (heightFlip y)) = y
    rw [hfix t (heightFlip y) hy]
    simp [heightFlip, Prod.ext_iff]
  · obtain ⟨φ, hm, hp, he⟩ := hσ i
    refine ⟨φ, hm, hp, fun s => ?_⟩
    have he' := he s
    show heightFlip (f 1 (heightFlip ((D.toFun i s).1, -(D.toFun i s).2))) = _
    simp [heightFlip, he', PlaneDiagram.mirrorImage, Prod.ext_iff]
    exact ⟨⟨rfl, rfl⟩, rfl⟩

/-- **The other curl**: the mirror image of a curl move of sign `ε` is one of sign `-ε`. -/
theorem mirrorImage_isCurlMove {D D₁ : PlaneDiagram} {ε : SignType} {K : Set (ℝ × ℝ)}
    (h : D.IsCurlMove ε K D₁) : D.mirrorImage.IsCurlMove (-ε) K D₁.mirrorImage := by
  obtain ⟨hd, hiso, h0, hrim, hc, hc₁, x, hx, ⟨i, p, j, q, hcr, hs⟩, harc⟩ := h
  refine ⟨hd, mirrorImage_isotopicIn hiso, ?_, hrim, hc, hc₁, x, ?_,
    ⟨j, q, i, p, ⟨hcr.2.1, hcr.1, neg_lt_neg hcr.2.2⟩, ?_⟩, harc⟩
  · rw [mirrorImage_crossings, h0]
  · rw [mirrorImage_crossings, hx]
  · rw [crossingSign_mirrorImage, hs]

/-- **Curl moves of sign `-1` exist.** -/
theorem exists_isCurlMove_neg : ∃ D K D₁, PlaneDiagram.IsCurlMove D (-1) K D₁ :=
  ⟨_, _, _, mirrorImage_isCurlMove plain_isCurlMove_curled⟩

/-- **A curl adds one crossing**: off the disc the double points stay. -/
theorem crossings_diff_of_isCurlMove {D D₁ : PlaneDiagram} {ε : SignType} {K : Set (ℝ × ℝ)}
    (h : D.IsCurlMove ε K D₁) : D₁.crossings \ K = D.crossings := by
  have hiff := fun x => mem_crossings_iff_of_isotopicIn (D := D) (D₁ := D₁) h.2.1 (x := x)
  ext x
  constructor
  · rintro ⟨hx, hK⟩
    exact (hiff x fun hi => hK (interior_subset hi)).2 hx
  · intro hx
    have hK : x ∉ K := fun hK => eq_empty_iff_forall_notMem.1 h.2.2.1 x ⟨hx, hK⟩
    exact ⟨(hiff x fun hi => hK (interior_subset hi)).1 hx, hK⟩

/-! ### The same diagram as immersed curves with over and under marks -/

/-- The plane of the diagrams as the Euclidean plane. -/
noncomputable def toEuclidean : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans (EuclideanSpace.equiv (Fin 2) ℝ).symm

/-- The components as plane curves of period `2π`. -/
noncomputable def planeCurve (D : PlaneDiagram) (i : Fin D.n) (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  toEuclidean (D.toFun i (s / (2 * π))).1

theorem hasDerivAt_planeCurve (D : PlaneDiagram) (i : Fin D.n) (s : ℝ) :
    HasDerivAt (planeCurve D i) ((2 * π)⁻¹ • toEuclidean (D.velocity i (s / (2 * π)))) s := by
  have h := toEuclidean.hasFDerivAt.comp_hasDerivAt (s / (2 * π))
    (hasDerivAt_velocity D i (s / (2 * π)))
  exact (h.scomp s ((hasDerivAt_id s).div_const (2 * π))).congr_deriv (by rw [one_div])

theorem sameParam_iff (D : PlaneDiagram) (i j : Fin D.n) (s t : ℝ) :
    Diagram.SameParam i j s t ↔ D.toFun i (s / (2 * π)) = D.toFun j (t / (2 * π)) := by
  constructor
  · rintro ⟨rfl, k, hk⟩
    have : s / (2 * π) = t / (2 * π) + k := by
      rw [div_add' _ _ _ (by positivity), ← hk]
      ring
    rw [this, toFun_add_intCast]
  · intro h
    obtain ⟨rfl, k, hk⟩ := D.eq _ _ _ _ h
    refine ⟨rfl, -k, ?_⟩
    rw [div_add' _ _ _ (by positivity)] at hk
    have := (div_left_inj' (by positivity : (2 * π) ≠ 0)).1 hk
    push_cast
    linarith

theorem planeCurve_eq_iff (D : PlaneDiagram) (i j : Fin D.n) (s t : ℝ) :
    planeCurve D i s = planeCurve D j t ↔
      (D.toFun i (s / (2 * π))).1 = (D.toFun j (t / (2 * π))).1 :=
  toEuclidean.injective.eq_iff

/-- The plane curves of `D` with the higher branch marked at every double point. -/
noncomputable def planeDiagram (D : PlaneDiagram) : Diagram.PlaneDiagram D.n where
  toFun := planeCurve D
  contDiff' i := toEuclidean.contDiff.comp
    ((contDiff_fst.comp (D.smooth i)).comp (contDiff_id.div_const _))
  periodic' i s := by
    simp only [planeCurve]
    rw [add_div, div_self (by positivity), D.periodic i]
  deriv_ne_zero' i s := by
    rw [(hasDerivAt_planeCurve D i s).deriv]
    exact smul_ne_zero (by positivity) (toEuclidean.map_ne_zero_iff.2 (velocity_ne_zero D i _))
  transversal' i j s t h hne := by
    rw [(hasDerivAt_planeCurve D i s).deriv, (hasDerivAt_planeCurve D j t).deriv,
      LinearIndependent.pair_iff]
    intro a b hab
    have hd := D.transverse i j _ _ ((planeCurve_eq_iff D i j s t).1 h)
      fun e => hne ((sameParam_iff D i j s t).2 e)
    rw [smul_smul, smul_smul, ← map_smul, ← map_smul, ← map_add, toEuclidean.map_eq_zero_iff,
      Prod.ext_iff] at hab
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_zero,
      Prod.snd_zero] at hab
    have hc : (2 * π)⁻¹ ≠ 0 := by positivity
    constructor
    · refine (mul_eq_zero.1 ((mul_eq_zero.1 (?_ : a * (2 * π)⁻¹ * _ = 0)).resolve_right hd)).resolve_right hc
      simp only [PlaneDiagram.velocity] at hab ⊢
      linear_combination (deriv (fun t => (D.toFun j t).1) (t / (2 * π))).2 * hab.1 -
        (deriv (fun t => (D.toFun j t).1) (t / (2 * π))).1 * hab.2
    · refine (mul_eq_zero.1 ((mul_eq_zero.1 (?_ : b * (2 * π)⁻¹ * _ = 0)).resolve_right hd)).resolve_right hc
      simp only [PlaneDiagram.velocity] at hab ⊢
      linear_combination (deriv (fun t => (D.toFun i t).1) (s / (2 * π))).1 * hab.2 -
        (deriv (fun t => (D.toFun i t).1) (s / (2 * π))).2 * hab.1
  no_triple' i j k s t u h h' := by
    simp only [sameParam_iff]
    rw [planeCurve_eq_iff] at h h'
    rcases D.no_triple i j k _ _ _ h (h.trans h') with e | e | e
    exacts [Or.inl e, Or.inr (Or.inr e), Or.inr (Or.inl e)]
  IsOver i s := ∃ j q, D.IsCrossing (D.toFun i (s / (2 * π))).1 i (s / (2 * π)) j q
  isOver_periodic' i s := by
    rw [add_div, div_self (by positivity)]
    simp only [PlaneDiagram.IsCrossing, D.periodic i (s / (2 * π))]
  isOver_crossing' i s := by
    rintro ⟨j, q, hc⟩
    have e : 2 * π * q / (2 * π) = q := mul_div_cancel_left₀ q (by positivity)
    refine ⟨j, 2 * π * q, (planeCurve_eq_iff D _ _ _ _).2 (by rw [e]; exact hc.2.1.symm), ?_⟩
    rw [sameParam_iff, e]
    exact fun h => (ne_of_gt hc.2.2) (congrArg Prod.snd h)
  isOver_xor' i j s t h hne := by
    rw [planeCurve_eq_iff] at h
    rw [sameParam_iff] at hne
    rcases lt_or_gt_of_ne (fun e => hne (Prod.ext h e)) with hlt | hlt
    · have hc : D.IsCrossing (D.toFun j (t / (2 * π))).1 j (t / (2 * π)) i (s / (2 * π)) :=
        ⟨rfl, h, hlt⟩
      refine iff_of_false ?_ (not_not_intro ⟨i, _, hc⟩)
      rintro ⟨k, u, hc'⟩
      rw [h] at hc'
      exact hne (isCrossing_unique hc hc').1.symm
    · refine iff_of_true ⟨j, _, rfl, h.symm, hlt⟩ ?_
      rintro ⟨k, u, hc'⟩
      rw [← h] at hc'
      exact hne (isCrossing_unique ⟨rfl, h.symm, hlt⟩ hc').1

/-- **The two forms of a link diagram agree**: the marked immersed curves read off from `D` have
the crossings of `D`, and their local writhe there is the sign of the crossing. -/
theorem planeDiagram_crossings (D : PlaneDiagram) :
    (planeDiagram D).crossings = toEuclidean '' D.crossings := by
  ext p
  constructor
  · rintro ⟨i, j, s, t, rfl, ht, hne⟩
    exact ⟨_, ⟨i, j, _, _, rfl, ((planeCurve_eq_iff D j i t s).1 ht),
      fun e => hne ((sameParam_iff D i j s t).2 e)⟩, rfl⟩
  · rintro ⟨_, ⟨i, j, s, t, rfl, ht, hne⟩, rfl⟩
    have e : ∀ q : ℝ, 2 * π * q / (2 * π) = q := fun q => mul_div_cancel_left₀ q (by positivity)
    refine ⟨i, j, 2 * π * s, 2 * π * t, ?_, ?_, ?_⟩
    · show toEuclidean (D.toFun i (2 * π * s / (2 * π))).1 = _
      rw [e]
    · show toEuclidean (D.toFun j (2 * π * t / (2 * π))).1 = _
      rw [e, ht]
    · rw [sameParam_iff, e, e]
      exact hne

theorem planeDet_planeCurve (D : PlaneDiagram) (i j : Fin D.n) (s t : ℝ) :
    Diagram.planeDet (deriv (planeDiagram D i) s) (deriv (planeDiagram D j) t) =
      (2 * π)⁻¹ ^ 2 * ((D.velocity i (s / (2 * π))).1 * (D.velocity j (t / (2 * π))).2 -
        (D.velocity i (s / (2 * π))).2 * (D.velocity j (t / (2 * π))).1) := by
  show Diagram.planeDet (deriv (planeCurve D i) s) (deriv (planeCurve D j) t) = _
  rw [(hasDerivAt_planeCurve D i s).deriv, (hasDerivAt_planeCurve D j t).deriv]
  simp [Diagram.planeDet, toEuclidean]
  ring

/-- **The two forms give a crossing the same sign.** -/
theorem planeDiagram_localWrithe (D : PlaneDiagram) (x : ℝ × ℝ) :
    (D.HasSign x 1 → (planeDiagram D).localWrithe (toEuclidean x) = 1) ∧
      (D.HasSign x (-1) → (planeDiagram D).localWrithe (toEuclidean x) = -1) := by
  have e : ∀ q : ℝ, 2 * π * q / (2 * π) = q := fun q => mul_div_cancel_left₀ q (by positivity)
  have hpos : 0 < (2 * π)⁻¹ ^ 2 := by positivity
  have fwd : ∀ ε, D.HasSign x ε → ∃ i j s t, planeDiagram D i s = toEuclidean x ∧
      planeDiagram D j t = toEuclidean x ∧ (planeDiagram D).IsOver i s ∧
      ¬ (planeDiagram D).IsOver j t ∧
      SignType.sign (Diagram.planeDet (deriv (planeDiagram D i) s) (deriv (planeDiagram D j) t)) =
        ε := by
    rintro ε ⟨i, p, j, q, hc, rfl⟩
    have hi : planeDiagram D i (2 * π * p) = toEuclidean x := by
      show toEuclidean (D.toFun i (2 * π * p / (2 * π))).1 = _
      rw [e, hc.1]
    have hj : planeDiagram D j (2 * π * q) = toEuclidean x := by
      show toEuclidean (D.toFun j (2 * π * q / (2 * π))).1 = _
      rw [e, hc.2.1]
    have ho : (planeDiagram D).IsOver i (2 * π * p) :=
      ⟨j, q, by rw [e, hc.1]; exact hc⟩
    have hne : ¬ Diagram.SameParam i j (2 * π * p) (2 * π * q) := by
      rw [sameParam_iff, e, e]
      exact fun h => (ne_of_gt hc.2.2) (congrArg Prod.snd h)
    refine ⟨i, j, _, _, hi, hj, ho,
      (((planeDiagram D).isOver_xor (hi.trans hj.symm) hne).1 ho), ?_⟩
    rw [planeDet_planeCurve, sign_mul, sign_pos hpos, one_mul, e, e]
    rfl
  have bwd : ∀ {i j : Fin D.n} {s t : ℝ}, planeDiagram D i s = toEuclidean x →
      planeDiagram D j t = toEuclidean x → (planeDiagram D).IsOver i s →
      ¬ (planeDiagram D).IsOver j t → D.HasSign x
        (SignType.sign (Diagram.planeDet (deriv (planeDiagram D i) s) (deriv (planeDiagram D j) t))) := by
    intro i j s t hi hj ho hu
    have hi' := toEuclidean.injective hi
    have hj' := toEuclidean.injective hj
    obtain ⟨k, u, hc⟩ := ho
    rw [hi'] at hc
    have hne : D.toFun i (s / (2 * π)) ≠ D.toFun j (t / (2 * π)) := by
      intro h
      obtain rfl := (D.eq _ _ _ _ h).1
      refine hu ⟨k, u, ?_⟩
      rw [hj']
      exact ⟨hj', hc.2.1, h ▸ hc.2.2⟩
    have hlt : (D.toFun j (t / (2 * π))).2 < (D.toFun i (s / (2 * π))).2 := by
      rcases lt_or_gt_of_ne (fun h => hne (Prod.ext (hi'.trans hj'.symm) h)) with h | h
      · exact (hu ⟨i, s / (2 * π), by rw [hj']; exact ⟨hj', hi', h⟩⟩).elim
      · exact h
    refine ⟨i, _, j, _, ⟨hi', hj', hlt⟩, ?_⟩
    rw [planeDet_planeCurve, sign_mul, sign_pos hpos, one_mul]
    rfl
  constructor
  · intro h
    obtain ⟨i, j, s, t, h1, h2, h3, h4, h5⟩ := fwd _ h
    unfold Diagram.PlaneDiagram.localWrithe
    rw [if_pos ⟨i, j, s, t, h1, h2, h3, h4, sign_eq_one_iff.1 h5⟩]
  · intro h
    obtain ⟨i, j, s, t, h1, h2, h3, h4, h5⟩ := fwd _ h
    unfold Diagram.PlaneDiagram.localWrithe
    rw [if_neg, if_pos ⟨i, j, s, t, h1, h2, h3, h4, sign_eq_neg_one_iff.1 h5⟩]
    rintro ⟨i', j', s', t', g1, g2, g3, g4, g5⟩
    have := hasSign_unique D h (bwd g1 g2 g3 g4)
    rw [sign_pos g5] at this
    exact absurd this (by decide)
/-! ### Curvature -/

/-- **Every component has a curvature**: its velocity in the plane is differentiable. -/
theorem differentiable_velocity (D : PlaneDiagram) (i : Fin D.n) :
    Differentiable ℝ (D.velocity i) :=
  (((contDiff_fst.comp (D.smooth i)).of_le (show (2 : WithTop ℕ∞) ≤ ∞ from
      WithTop.coe_le_coe.2 le_top)).deriv').differentiable one_ne_zero

/-! ### Reversal of some components -/

/-- The factor of the parameter of the component `i` when the components in `S` are reversed. -/
def turn (D : PlaneDiagram) (S : Finset (Fin D.n)) (i : Fin D.n) : ℝ := if i ∈ S then -1 else 1

theorem turn_mul_self (D : PlaneDiagram) (S : Finset (Fin D.n)) (i : Fin D.n) :
    turn D S i * turn D S i = 1 := by
  unfold turn
  split <;> norm_num

theorem turn_ne_zero (D : PlaneDiagram) (S : Finset (Fin D.n)) (i : Fin D.n) :
    turn D S i ≠ 0 := fun h => by simpa [h] using turn_mul_self D S i

theorem deriv_comp_turn_fst (D : PlaneDiagram) (S : Finset (Fin D.n)) (i : Fin D.n) (t : ℝ) :
    deriv (fun t => (D.toFun i (turn D S i * t)).1) t =
      turn D S i • deriv (fun t => (D.toFun i t).1) (turn D S i * t) :=
  deriv_comp_mul_left (turn D S i) (fun t => (D.toFun i t).1) t

/-- The same curves in space, the components in `S` run backwards. -/
noncomputable def reverseOn (D : PlaneDiagram) (S : Finset (Fin D.n)) : PlaneDiagram :=
  ⟨D.n, fun i t => D.toFun i (turn D S i * t),
    fun i => (D.smooth i).comp (contDiff_const.mul contDiff_id),
    fun i t => by
      show D.toFun i (turn D S i * (t + 1)) = D.toFun i (turn D S i * t)
      rw [mul_add, mul_one]
      unfold turn
      split
      · simpa using (D.periodic i (-1 * t + -1)).symm
      · exact D.periodic i _,
    fun i j s t h => by
      obtain ⟨hij, k, hk⟩ := D.eq i j (turn D S i * s) (turn D S j * t) h
      subst hij
      refine ⟨rfl, ?_⟩
      unfold turn at hk
      split at hk
      · exact ⟨-k, by push_cast; linarith⟩
      · exact ⟨k, by linarith⟩,
    fun i t => by
      rw [deriv_comp_turn_fst]
      exact smul_ne_zero (turn_ne_zero D S i) (D.deriv_ne_zero i _),
    fun i j k s t u h h' => D.no_triple i j k _ _ _ h h',
    fun i j s t h hne => by
      rw [deriv_comp_turn_fst, deriv_comp_turn_fst]
      have := mul_ne_zero (mul_ne_zero (turn_ne_zero D S i) (turn_ne_zero D S j))
        (D.transverse i j _ _ h hne)
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      convert this using 1
      ring,
    D.finite.subset fun _ ⟨i, j, s, t, h1, h2, h3⟩ => ⟨i, j, _, _, h1, h2, h3⟩⟩

/-- Reversal keeps the upper and the lower branch. -/
theorem reverseOn_isCrossing (D : PlaneDiagram) (S : Finset (Fin D.n)) (x : ℝ × ℝ)
    (i j : Fin D.n) (p q : ℝ) :
    (reverseOn D S).IsCrossing x i p j q ↔
      D.IsCrossing x i (turn D S i * p) j (turn D S j * q) :=
  Iff.rfl

/-- Reversal keeps the double points. -/
theorem reverseOn_crossings (D : PlaneDiagram) (S : Finset (Fin D.n)) :
    (reverseOn D S).crossings = D.crossings := by
  ext x
  simp only [mem_crossings_iff_exists_isCrossing]
  refine ⟨fun ⟨i, p, j, q, h⟩ => ⟨i, _, j, _, (reverseOn_isCrossing D S x i j p q).1 h⟩,
    fun ⟨i, p, j, q, h⟩ => ⟨i, turn D S i * p, j, turn D S j * q, ?_⟩⟩
  rw [reverseOn_isCrossing, ← mul_assoc, ← mul_assoc, turn_mul_self, turn_mul_self, one_mul,
    one_mul]
  exact h

/-- The double point `x` has exactly one branch on a component in `S`. -/
def IsMixed (D : PlaneDiagram) (S : Finset (Fin D.n)) (x : ℝ × ℝ) : Prop :=
  ∃ i p j q, D.IsCrossing x i p j q ∧ ¬ (i ∈ S ↔ j ∈ S)

open Classical in
/-- **A sign changes exactly at a mixed double point.** -/
theorem reverseOn_hasSign (D : PlaneDiagram) (S : Finset (Fin D.n)) (x : ℝ × ℝ) (ε : SignType) :
    (reverseOn D S).HasSign x ε ↔ D.HasSign x (if IsMixed D S x then -ε else ε) := by
  have key : ∀ {i p j q}, D.IsCrossing x i (turn D S i * p) j (turn D S j * q) →
      (reverseOn D S).crossingSign i p j q =
        (if IsMixed D S x then -1 else 1) * D.crossingSign i (turn D S i * p) j (turn D S j * q) := by
    intro i p j q h
    have hm : IsMixed D S x ↔ ¬ (i ∈ S ↔ j ∈ S) := by
      refine ⟨fun ⟨i', p', j', q', h', hne⟩ => ?_, fun hne => ⟨i, _, j, _, h, hne⟩⟩
      obtain ⟨e1, e2⟩ := isCrossing_unique h h'
      rwa [(D.eq _ _ _ _ e1).1, (D.eq _ _ _ _ e2).1]
    have hv : ∀ k t, (reverseOn D S).velocity k t = turn D S k • D.velocity k (turn D S k * t) :=
      fun k t => deriv_comp_turn_fst D S k t
    show SignType.sign _ = _
    erw [hv i p, hv j q]
    rw [PlaneDiagram.crossingSign]
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
      simp [turn, hi, hj, hm, ← Left.sign_neg] <;> congr 1 <;> ring
  constructor
  · rintro ⟨(i : Fin D.n), p, (j : Fin D.n), q, h, rfl⟩
    have h' : D.IsCrossing x i (turn D S i * p) j (turn D S j * q) := h
    refine ⟨i, _, j, _, h', ?_⟩
    rw [key h']
    split_ifs <;> simp
  · rintro ⟨i, p, j, q, h, hs⟩
    have e : ∀ k t, turn D S k * (turn D S k * t) = t := fun k t => by
      rw [← mul_assoc, turn_mul_self, one_mul]
    refine ⟨i, turn D S i * p, j, turn D S j * q, (reverseOn_isCrossing D S x i j _ _).2 (by rw [e, e]; exact h), ?_⟩
    rw [key (by rw [e, e]; exact h), e, e, hs]
    split_ifs <;> simp

open Classical in
/-- The weighted number of mixed double points, `+1` for a negative one and `-1` for a positive
one: twice the linking number of the components in `S` and the others, for these weights. -/
noncomputable def twiceLinking (D : PlaneDiagram) (S : Finset (Fin D.n)) : ℤ :=
  (D.crossingFinset.filter fun x => IsMixed D S x ∧ D.HasSign x (-1)).card -
    (D.crossingFinset.filter fun x => IsMixed D S x ∧ D.HasSign x 1).card

/-- **Reversal of components moves the numbers of signed double points by twice the linking
number**: if `x` counts the negative and `y` the positive double points, then `x` drops by
`2l` and `y` rises by `2l`, while the double points stay. -/
theorem reverseOn_numNeg_numPos (D : PlaneDiagram) (S : Finset (Fin D.n)) :
    (reverseOn D S).crossingFinset = D.crossingFinset ∧
      ((reverseOn D S).numNeg : ℤ) = D.numNeg - twiceLinking D S ∧
      ((reverseOn D S).numPos : ℤ) = D.numPos + twiceLinking D S := by
  classical
  have hc : (reverseOn D S).crossingFinset = D.crossingFinset :=
    Finset.coe_injective <| by rw [coe_crossingFinset, coe_crossingFinset, reverseOn_crossings]
  refine ⟨hc, ?_, ?_⟩ <;>
  · simp only [PlaneDiagram.numNeg, PlaneDiagram.numPos, twiceLinking]
    rw [hc]
    simp only [Finset.card_filter, Nat.cast_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      reverseOn_hasSign]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hne : ¬ (D.HasSign x 1 ∧ D.HasSign x (-1)) := fun h =>
      absurd (hasSign_unique D h.1 h.2) (by decide)
    by_cases hm : IsMixed D S x <;> by_cases hp : D.HasSign x 1 <;>
      by_cases hn : D.HasSign x (-1) <;> simp_all

/-- The two crossings of two circles in the place of the pushed pair: at `(c, 13/10)` the sign is
that of `c` when the pushed circle is the upper one, and the opposite sign otherwise. -/
theorem pair_sign {z : ℝ → ℝ} {c : ℝ} {t : ℝ} (hc : cos (2 * π * t) = c) (hc2 : c ^ 2 = 9 / 25)
    (h : (TangencyPair.lifted z t).1 = (c, 13 / 10)) :
    SignType.sign ((deriv (fun t => (TangencyPair.lifted z t).1) t).1 *
        (deriv (fun t => (TangencyPair.north t).1) t).2 -
      (deriv (fun t => (TangencyPair.lifted z t).1) t).2 *
        (deriv (fun t => (TangencyPair.north t).1) t).1) = SignType.sign c := by
  have h2 : sin (2 * π * t) + 1 / 2 * TangencyPair.gate t = 13 / 10 := congrArg Prod.snd h
  have hs : sin (2 * π * t) = 4 / 5 := by
    have := sin_sq_add_cos_sq (2 * π * t)
    rw [hc, hc2] at this
    nlinarith [TangencyPair.gate_le_one t]
  rw [(TangencyPair.hasDerivAt_lifted z t).deriv, (TangencyPair.hasDerivAt_north t).deriv,
    TangencyPair.deriv_gate_of_plateau (by rw [hc, hc2]; norm_num) (by rw [hs]; norm_num), hs, hc]
  have e : -(2 * π) * (4 / 5) * -(2 * π * c) -
      (2 * π * c + 1 / 2 * 0) * (-(2 * π) * (4 / 5)) = 32 / 5 * π ^ 2 * c := by ring
  rw [e, sign_mul, sign_pos (by positivity : (0 : ℝ) < 32 / 5 * π ^ 2), one_mul]

theorem pair_crossingFinset_eq {D : PlaneDiagram}
    (h : D.crossings = {(3 / 5, 13 / 10), (-3 / 5, 13 / 10)}) :
    D.crossingFinset = {((3 : ℝ) / 5, (13 : ℝ) / 10), ((-3 : ℝ) / 5, (13 : ℝ) / 10)} :=
  Finset.coe_injective <| by rw [coe_crossingFinset, h]; simp

theorem clasp_hasSign : (clasp.HasSign (3 / 5, 13 / 10) 1 ∧ clasp.HasSign (-3 / 5, 13 / 10) 1) ∧
    IsMixed clasp {(0 : Fin 2)} (3 / 5, 13 / 10) ∧
      IsMixed clasp {(0 : Fin 2)} (-3 / 5, 13 / 10) := by
  obtain ⟨t, -, hc, e1, e2⟩ := TangencyPair.exists_crossing_param (fun t => cos (2 * π * t))
    (c := 3 / 5) (by norm_num)
  obtain ⟨u, -, hc', e1', e2'⟩ := TangencyPair.exists_crossing_param (fun t => cos (2 * π * t))
    (c := -3 / 5) (by norm_num)
  have ht : clasp.IsCrossing (3 / 5, 13 / 10) (0 : Fin 2) t (1 : Fin 2) t := by
    refine ⟨e1, e2, ?_⟩
    change (0 : ℝ) < cos (2 * π * t)
    rw [hc]
    norm_num
  have hu : clasp.IsCrossing (-3 / 5, 13 / 10) (1 : Fin 2) u (0 : Fin 2) u := by
    refine ⟨e2', e1', ?_⟩
    change cos (2 * π * u) < 0
    rw [hc']
    norm_num
  refine ⟨⟨⟨_, _, _, _, ht, ?_⟩, _, _, _, _, hu, ?_⟩,
    ⟨_, _, _, _, ht, fun h => absurd (h.1 (Finset.mem_singleton.2 rfl))
      (fun h => absurd (show (1 : Fin 2) = 0 from Finset.mem_singleton.1 h) (by decide))⟩,
    _, _, _, _, hu, fun h => absurd (h.2 (Finset.mem_singleton.2 rfl))
      (fun h => absurd (show (1 : Fin 2) = 0 from Finset.mem_singleton.1 h) (by decide))⟩
  · exact (pair_sign hc (by norm_num) e1).trans (sign_pos (by norm_num))
  · have := pair_sign hc' (by norm_num) e1'
    rw [sign_neg (by norm_num : (-3 : ℝ) / 5 < 0)] at this
    have h' := congrArg (fun s : SignType => -s) this
    simp only [neg_neg, ← Left.sign_neg, neg_sub] at h'
    refine Eq.trans ?_ h'
    show SignType.sign _ = SignType.sign _
    congr 1
    simp only [PlaneDiagram.velocity, clasp, TangencyPair.pair, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring

/-- **The clasp**: two positive double points; with one circle run backwards, two negative
ones. -/
theorem clasp_reverseOn :
    (clasp.numPos = 2 ∧ clasp.numNeg = 0) ∧ twiceLinking clasp {(0 : Fin 2)} = -2 ∧
      (reverseOn clasp {(0 : Fin 2)}).numPos = 0 ∧
      (reverseOn clasp {(0 : Fin 2)}).numNeg = 2 := by
  classical
  obtain ⟨⟨hp, hq⟩, hm, hm'⟩ := clasp_hasSign
  have hnp : ∀ {x}, clasp.HasSign x 1 → ¬ clasp.HasSign x (-1) := fun h h' =>
    absurd (hasSign_unique _ h h') (by decide)
  have hc := pair_crossingFinset_eq (D := clasp)
    (TangencyPair.pair_crossings cos_angle_periodic cos_angle_ne_zero)
  have h1 : clasp.numPos = 2 ∧ clasp.numNeg = 0 := by
    unfold PlaneDiagram.numPos PlaneDiagram.numNeg
    rw [hc]
    simp [Finset.filter_insert, Finset.filter_singleton, hp, hq, hnp hp, hnp hq]
    norm_num
  have h2 : twiceLinking clasp {(0 : Fin 2)} = -2 := by
    unfold twiceLinking
    rw [hc]
    simp [Finset.filter_insert, Finset.filter_singleton, hp, hq, hnp hp, hnp hq, hm, hm']
    norm_num
  obtain ⟨-, hN, hP⟩ := reverseOn_numNeg_numPos clasp {(0 : Fin 2)}
  rw [h1.1, h2] at hP
  rw [h1.2, h2] at hN
  exact ⟨h1, h2, by omega, by omega⟩

/-- **One circle lying over the other**: one double point of each sign, and as many after one
circle is run backwards. -/
theorem pushedPair_reverseOn {e : ℝ} (he : 0 < e) :
    ((pushedPair e he.ne').numPos = 1 ∧ (pushedPair e he.ne').numNeg = 1) ∧
      twiceLinking (pushedPair e he.ne') {(0 : Fin 2)} = 0 ∧
      (reverseOn (pushedPair e he.ne') {(0 : Fin 2)}).numPos = 1 ∧
      (reverseOn (pushedPair e he.ne') {(0 : Fin 2)}).numNeg = 1 := by
  classical
  obtain ⟨t, -, hc, e1, e2⟩ := TangencyPair.exists_crossing_param (fun _ => e) (c := 3 / 5)
    (by norm_num)
  obtain ⟨u, -, hc', e1', e2'⟩ := TangencyPair.exists_crossing_param (fun _ => e) (c := -3 / 5)
    (by norm_num)
  have ht : (pushedPair e he.ne').IsCrossing (3 / 5, 13 / 10) (0 : Fin 2) t (1 : Fin 2) t :=
    ⟨e1, e2, he⟩
  have hu : (pushedPair e he.ne').IsCrossing (-3 / 5, 13 / 10) (0 : Fin 2) u (1 : Fin 2) u :=
    ⟨e1', e2', he⟩
  have hp : (pushedPair e he.ne').HasSign (3 / 5, 13 / 10) 1 :=
    ⟨_, _, _, _, ht, (pair_sign hc (by norm_num) e1).trans (sign_pos (by norm_num))⟩
  have hq : (pushedPair e he.ne').HasSign (-3 / 5, 13 / 10) (-1) :=
    ⟨_, _, _, _, hu, (pair_sign hc' (by norm_num) e1').trans (sign_neg (by norm_num))⟩
  have hmixed : ∀ {x p q}, (pushedPair e he.ne').IsCrossing x (0 : Fin 2) p (1 : Fin 2) q →
      IsMixed (pushedPair e he.ne') {(0 : Fin 2)} x := fun h =>
    ⟨_, _, _, _, h, fun h => absurd (h.1 (Finset.mem_singleton.2 rfl))
      (fun h => absurd (show (1 : Fin 2) = 0 from Finset.mem_singleton.1 h) (by decide))⟩
  have hm := hmixed ht
  have hm' := hmixed hu
  have hp' : ¬ (pushedPair e he.ne').HasSign (3 / 5, 13 / 10) (-1) := fun h =>
    absurd (hasSign_unique _ hp h) (by decide)
  have hq' : ¬ (pushedPair e he.ne').HasSign (-3 / 5, 13 / 10) 1 := fun h =>
    absurd (hasSign_unique _ h hq) (by decide)
  have hc := pair_crossingFinset_eq (D := pushedPair e he.ne') (pushedPair_crossings e he.ne')
  have h1 : (pushedPair e he.ne').numPos = 1 ∧ (pushedPair e he.ne').numNeg = 1 := by
    unfold PlaneDiagram.numPos PlaneDiagram.numNeg
    rw [hc]
    simp [Finset.filter_insert, Finset.filter_singleton, hp, hq, hp', hq']
  have h2 : twiceLinking (pushedPair e he.ne') {(0 : Fin 2)} = 0 := by
    unfold twiceLinking
    rw [hc]
    simp [Finset.filter_insert, Finset.filter_singleton, hp, hq, hp', hq', hm, hm']
  obtain ⟨-, hN, hP⟩ := reverseOn_numNeg_numPos (pushedPair e he.ne') {(0 : Fin 2)}
  rw [h1.1, h2] at hP
  rw [h1.2, h2] at hN
  exact ⟨h1, h2, by omega, by omega⟩


end DiagramSanity

end Khovanov
