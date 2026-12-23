/-
Tests for the Gauss diagram of a projection.
-/
import Canon.Virtual.GaussDiagramOf
import Canon.GaussDiagram.Reidemeister
import Canon.Lemmas.Virtual.Pairs
import Canon.Lemmas.Virtual.TorusLift
import Canon.Lemmas.Diagram.PlaneLift
import Canon.Lemmas.Diagram.OverlappingCircles
import Canon.Lemmas.Diagram.CurveFamilies
import Canon.Lemmas.Virtual.CrossingExamples
import Canon.Lemmas.Virtual.GaussDiagramMap
import Canon.Lemmas.GaussDiagram.Crossings
import Canon.Lemmas.GaussDiagram.Lissajous
import Canon.Lemmas.Virtual.SurfaceMap
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.GaussDiagram.Symmetry

/-!
# Tests for the Gauss diagram of a projection

The tests on links in thickened surfaces use the virtual Hopf link in the thickened torus: the
meridian at level two thirds over the longitude at level one third.  Its Gauss diagram is one
arrow from the circle of the meridian to the circle of the longitude, of sign `1` for the standard
orientation of the torus.  The fan, three circles parallel to the meridian over the longitude,
has three such arrows; their heads come in a definite cyclic order along the circle of the
longitude.

The tests on plane diagrams prove that a plane diagram has a Gauss diagram, unique up to the
numbering of the arrows, with one arrow for each crossing, the sign of the arrow being the local
writhe of the crossing; they say what the mirror image and the reverse of the diagram do to it;
and they compute it for diagrams without crossings, for the figure-eight curve with one positive
crossing and for a Lissajous diagram with two negative crossings, together with Gauss diagrams
that are not theirs (wrong sign, arrows turned around).  Between two circles the arrows of the two
directions balance, so the one-arrow diagram of the virtual Hopf link comes from no plane diagram.
Two unit circles that cross twice give the diagrams with arrows between two circles: the second
circle over the first at both crossings (two arrows from the second circle to the first, of
opposite signs), and the two circles linked (one positive arrow each way).

The last tests are on the rule of signs itself, the positive pairs of vectors of an oriented
plane: in coordinates they are the pairs of positive determinant, they are bases, exactly one
order of a basis is positive, and the opposite orientation has the opposite positive pairs.
-/

namespace Virtual

namespace SurfaceLink

open scoped Manifold ContDiff
open Virtual.Witnesses

/-! ### Gauss diagrams used in the tests -/

/-- The Gauss diagram on `n` circles without arrows. -/
abbrev emptyGauss (n : ℕ) : GaussDiagramB n where
  arrows := 0
  circle := fun _ => Cycle.nil
  nodup := fun _ => Cycle.nodup_nil
  mem_iff := fun e => e.1.elim0
  sign := fun _ => 1

/-- Two circles joined by one arrow of sign `s`, from the first circle to the second. -/
abbrev arrowGauss (s : ℤˣ) : GaussDiagramB 2 where
  arrows := 1
  circle := ![(↑[((0 : Fin 1), false)] : Cycle (Fin 1 × Bool)), ↑[((0 : Fin 1), true)]]
  nodup := by decide
  mem_iff := by decide
  sign := fun _ => s

/-- Two circles joined by one arrow of sign `s`, from the second circle to the first. -/
abbrev arrowGaussRev (s : ℤˣ) : GaussDiagramB 2 where
  arrows := 1
  circle := ![(↑[((0 : Fin 1), true)] : Cycle (Fin 1 × Bool)), ↑[((0 : Fin 1), false)]]
  nodup := by decide
  mem_iff := by decide
  sign := fun _ => s

/-- Two circles joined by two positive arrows from the first circle to the second. -/
abbrev twoArrowGauss : GaussDiagramB 2 where
  arrows := 2
  circle := ![(↑[((0 : Fin 2), false), (1, false)] : Cycle (Fin 2 × Bool)),
    ↑[((0 : Fin 2), true), (1, true)]]
  nodup := by decide
  mem_iff := by decide
  sign := fun _ => 1

/-- Four circles and three positive arrows, one from each of the first three circles to the
fourth; along the fourth circle the heads are met in the order of the arrows. -/
abbrev fanGauss : GaussDiagramB 4 where
  arrows := 3
  circle := ![(↑[((0 : Fin 3), false)] : Cycle (Fin 3 × Bool)), ↑[((1 : Fin 3), false)],
    ↑[((2 : Fin 3), false)], ↑[((0 : Fin 3), true), (1, true), (2, true)]]
  nodup := by decide
  mem_iff := by decide
  sign := fun _ => 1

/-- The diagram `fanGauss` with the heads of the arrows met in the opposite cyclic order along
the fourth circle. -/
abbrev fanGaussReversed : GaussDiagramB 4 where
  arrows := 3
  circle := ![(↑[((0 : Fin 3), false)] : Cycle (Fin 3 × Bool)), ↑[((1 : Fin 3), false)],
    ↑[((2 : Fin 3), false)], ↑[((0 : Fin 3), true), (2, true), (1, true)]]
  nodup := by decide
  mem_iff := by decide
  sign := fun _ => 1

/-! ### The virtual Hopf link -/

/-- The Gauss diagram of the virtual Hopf link.  The link `hopfPair` lies in the thickened torus
`Circle × Circle`, with its standard orientation: its first component is the meridian
`t ↦ (e^{it}, 1)` at height `2/3`, its second component the longitude `t ↦ (1, e^{it})` at height
`1/3`.  Its Gauss diagram is one arrow from the circle of the meridian, the upper component, to
the circle of the longitude.  The sign of the arrow is `1`: for the standard orientation of the
torus the direction of the meridian followed by the direction of the longitude is a positive
frame. -/
theorem hopf_hasGaussDiagram :
    hopfPair.orientation = Surface.torusOrientation ∧
      (∀ t : ℝ, hopfPair.proj (0 : Fin 2) t = (Circle.exp t, 1) ∧
        hopfPair.height (0 : Fin 2) t = 2 / 3) ∧
      (∀ t : ℝ, hopfPair.proj (1 : Fin 2) t = (1, Circle.exp t) ∧
        hopfPair.height (1 : Fin 2) t = 1 / 3) ∧
      hopfPair.HasGaussDiagram (arrowGauss 1) := by
  refine ⟨rfl, fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, ?_⟩
  have hlt : ((third : unitInterval) : ℝ) < ((twoThirds : unitInterval) : ℝ) := by
    norm_num [third, twoThirds]
  have hpi := Real.pi_pos
  refine ⟨hopfPairAt_isRegular _ _ _ _ _, fun i => ![[((0 : Fin 1), false)], [(0, true)]] i,
    fun _ => 0, fun i => ?_, fun i => ?_, fun _ => ⟨le_rfl, by positivity⟩,
    fun (a : Fin 1) (i : Fin 2) (j : Fin 2) hi hj => ?_, fun i s j t hs hs' ht ht' hc => ?_⟩
  · have h : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
    rcases h i with rfl | rfl <;> rfl
  · have h : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
    rcases h i with rfl | rfl <;> simp
  · have hi0 : i = 0 := by
      have h : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
      rcases h i with rfl | rfl
      · rfl
      · simp at hi
    have hj1 : j = 1 := by
      have h : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
      rcases h j with rfl | rfl
      · simp at hj
      · rfl
    subst hi0 hj1
    exact ⟨(hopfPairAt_cross_iff_of_lt _ _ _ _ _ hlt 0 1 le_rfl (by positivity) le_rfl
      (by positivity)).2 ⟨rfl, rfl, rfl, rfl⟩, iff_of_true rfl (hopfPairAt_pos _ _ _ _ _)⟩
  · obtain ⟨rfl, rfl, rfl, rfl⟩ :=
      (hopfPairAt_cross_iff_of_lt _ _ _ _ _ hlt i j hs hs' ht ht').1 hc
    exact ⟨0, by simp, by simp, rfl, rfl⟩

/-- The arrow of the virtual Hopf link is not negative. -/
theorem hopf_not_negative : ¬ hopfPair.HasGaussDiagram (arrowGauss (-1)) := by
  intro h
  obtain ⟨σ, h1, h2⟩ := hopf_hasGaussDiagram.2.2.2.exists_equiv h
  revert σ
  decide

/-- The arrow of the virtual Hopf link does not point from the longitude, which is the lower
component, to the meridian. -/
theorem hopf_not_reversed (s : ℤˣ) : ¬ hopfPair.HasGaussDiagram (arrowGaussRev s) := by
  intro h
  rcases Int.units_eq_one_or s with rfl | rfl
  · obtain ⟨σ, h1, -⟩ := hopf_hasGaussDiagram.2.2.2.exists_equiv h
    revert σ
    decide
  · obtain ⟨σ, h1, -⟩ := hopf_hasGaussDiagram.2.2.2.exists_equiv h
    revert σ
    decide

/-- The virtual Hopf link has a crossing: the diagram without arrows is not its Gauss diagram. -/
theorem hopf_not_emptyGauss : ¬ hopfPair.HasGaussDiagram (emptyGauss 2) := by
  intro h
  obtain ⟨σ, -, -⟩ := hopf_hasGaussDiagram.2.2.2.exists_equiv h
  exact absurd (Fintype.card_congr σ) (by decide)

/-- The virtual Hopf link has one crossing only, recorded once: the diagram with two arrows from
the circle of the meridian to the circle of the longitude is not its Gauss diagram. -/
theorem hopf_not_twoArrowGauss : ¬ hopfPair.HasGaussDiagram twoArrowGauss := by
  intro h
  obtain ⟨σ, -, -⟩ := hopf_hasGaussDiagram.2.2.2.exists_equiv h
  exact absurd (Fintype.card_congr σ) (by decide)

/-- Exchanging the levels of the two components reverses the arrow and changes its sign.  The
link `hopfPairSwapped` is the meridian `t ↦ (e^{it}, 1)` at height `1/3` and the longitude
`t ↦ (1, e^{it})` at height `2/3` in the thickened torus: now the longitude lies over the
meridian, and the Gauss diagram is one arrow of sign `-1` from the circle of the longitude to the
circle of the meridian. -/
theorem hopfSwapped_hasGaussDiagram :
    hopfPairSwapped.orientation = Surface.torusOrientation ∧
      (∀ t : ℝ, hopfPairSwapped.proj (0 : Fin 2) t = (Circle.exp t, 1) ∧
        hopfPairSwapped.height (0 : Fin 2) t = 1 / 3) ∧
      (∀ t : ℝ, hopfPairSwapped.proj (1 : Fin 2) t = (1, Circle.exp t) ∧
        hopfPairSwapped.height (1 : Fin 2) t = 2 / 3) ∧
      hopfPairSwapped.HasGaussDiagram (arrowGaussRev (-1)) := by
  refine ⟨rfl, fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, ?_⟩
  have hlt : ((third : unitInterval) : ℝ) < ((twoThirds : unitInterval) : ℝ) := by
    norm_num [third, twoThirds]
  have hpi := Real.pi_pos
  refine ⟨hopfPairAt_isRegular _ _ _ _ _, fun i => ![[((0 : Fin 1), true)], [(0, false)]] i,
    fun _ => 0, fun i => ?_, fun i => ?_, fun _ => ⟨le_rfl, by positivity⟩,
    fun (a : Fin 1) (i : Fin 2) (j : Fin 2) hi hj => ?_, fun i s j t hs hs' ht ht' hc => ?_⟩
  · have h : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
    rcases h i with rfl | rfl <;> rfl
  · have h : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
    rcases h i with rfl | rfl <;> simp
  · have hi1 : i = 1 := by
      have h : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
      rcases h i with rfl | rfl
      · simp at hi
      · rfl
    have hj0 : j = 0 := by
      have h : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
      rcases h j with rfl | rfl
      · rfl
      · simp at hj
    subst hi1 hj0
    exact ⟨(hopfPairAt_cross_iff_of_gt _ _ _ _ _ hlt 1 0 le_rfl (by positivity) le_rfl
      (by positivity)).2 ⟨rfl, rfl, rfl, rfl⟩,
      iff_of_false (fun h => absurd h (by revert a; decide)) (hopfPairAt_not_pos_swap _ _ _ _ _)⟩
  · obtain ⟨rfl, rfl, rfl, rfl⟩ :=
      (hopfPairAt_cross_iff_of_gt _ _ _ _ _ hlt i j hs hs' ht ht').1 hc
    exact ⟨0, by simp, by simp, rfl, rfl⟩

/-! ### Three parallel circles over the longitude -/

/-- The Gauss diagram of the fan.  The link `fanPair` lies in the thickened torus, with its
standard orientation: its first three components are the circles `t ↦ (e^{it}, e^{i})`,
`t ↦ (e^{it}, e^{2i})` and `t ↦ (e^{it}, e^{3i})`, parallel to the meridian, at height `2/3`, and
its fourth component is the longitude `t ↦ (1, e^{it})` at height `1/3`.  Its Gauss diagram has
one positive arrow from the circle of each of the three parallel circles to the circle of the
longitude.  The longitude passes under the three circles at the times `1`, `2` and `3`, so the
heads of the three arrows are met in this order along its circle. -/
theorem fan_hasGaussDiagram :
    fanPair.orientation = Surface.torusOrientation ∧
      (∀ (a : Fin 3) (t : ℝ),
        fanPair.proj a.castSucc t = (Circle.exp t, Circle.exp ((a : ℕ) + 1)) ∧
          fanPair.height a.castSucc t = 2 / 3) ∧
      (∀ t : ℝ, fanPair.proj (Fin.last 3) t = (1, Circle.exp t) ∧
        fanPair.height (Fin.last 3) t = 1 / 3) ∧
      fanPair.HasGaussDiagram fanGauss := by
  refine ⟨rfl, fun a t => ⟨?_, ?_⟩, fun t => ⟨?_, ?_⟩, ?_⟩
  · rw [fanPair_proj, fanShadow_castSucc]
    rfl
  · rw [fanPair_height, fanLevel_castSucc]
    rfl
  · rw [fanPair_proj, fanShadow_last]
    rfl
  · rw [fanPair_height, fanLevel_last]
    rfl
  have hpi := Real.two_le_pi
  have hmem : ∀ (a : Fin 3) (i j : Fin 4),
      (a, false) ∈ (![[((0 : Fin 3), false)], [(1, false)], [(2, false)],
        [(0, true), (1, true), (2, true)]] : Fin 4 → List (Fin 3 × Bool)) i →
      (a, true) ∈ (![[((0 : Fin 3), false)], [(1, false)], [(2, false)],
        [(0, true), (1, true), (2, true)]] : Fin 4 → List (Fin 3 × Bool)) j →
      i = a.castSucc ∧ j = Fin.last 3 := by decide
  have hF : ∀ a : Fin 3, (a, false) ∈ (![[((0 : Fin 3), false)], [(1, false)], [(2, false)],
      [(0, true), (1, true), (2, true)]] : Fin 4 → List (Fin 3 × Bool)) a.castSucc := by decide
  have hT : ∀ a : Fin 3, (a, true) ∈ (![[((0 : Fin 3), false)], [(1, false)], [(2, false)],
      [(0, true), (1, true), (2, true)]] : Fin 4 → List (Fin 3 × Bool)) (Fin.last 3) := by decide
  have ha : ∀ a : Fin 3, (0 : ℝ) ≤ ((a : ℕ) : ℝ) + 1 ∧ ((a : ℕ) : ℝ) + 1 < 2 * Real.pi := by
    intro a
    have h2 : ((a : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ a.2
    exact ⟨by positivity, by linarith⟩
  refine ⟨fanPair_isRegular,
    ![[((0 : Fin 3), false)], [(1, false)], [(2, false)], [(0, true), (1, true), (2, true)]],
    fun e => cond e.2 (((e.1 : ℕ) : ℝ) + 1) 0, fun i => ?_, fun i => ?_, fun e => ?_,
    fun (a : Fin 3) (i : Fin 4) (j : Fin 4) hi hj => ?_, fun i s j t hs hs' ht ht' hc => ?_⟩
  · have h : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
    rcases h i with rfl | rfl | rfl | rfl <;> rfl
  · have h : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
    rcases h i with rfl | rfl | rfl | rfl <;> simp
  · obtain ⟨a, b⟩ := e
    cases b
    · exact ⟨le_rfl, by positivity⟩
    · exact ha a
  · obtain ⟨rfl, rfl⟩ := hmem a i j hi hj
    exact ⟨(fanPair_cross_iff a.castSucc (Fin.last 3) (s := 0) (t := ((a : ℕ) : ℝ) + 1) le_rfl
      (by positivity) (ha a).1 (ha a).2).2 ⟨a, rfl, rfl, rfl, rfl⟩,
      iff_of_true rfl (fanPair_pos a)⟩
  · obtain ⟨a, rfl, rfl, rfl, rfl⟩ := (fanPair_cross_iff i j hs hs' ht ht').1 hc
    exact ⟨a, hF a, hT a, rfl, rfl⟩

/-- The heads of the three arrows of the fan are not met in the opposite cyclic order: the
Gauss diagram records the order in which the longitude passes under the three circles. -/
theorem fan_not_reversed : ¬ fanPair.HasGaussDiagram fanGaussReversed := by
  intro h
  obtain ⟨σ, h1, -⟩ := fan_hasGaussDiagram.2.2.2.exists_equiv h
  revert σ
  decide

/-! ### Knots without crossings, and projections that are not regular -/

/-- The knot `meridianPair` is the meridian `t ↦ (e^{it}, 1)` of the torus, in the thickened
torus with its standard orientation.  Its projection has no crossing: its Gauss diagrams are the
diagrams on one circle without arrows. -/
theorem meridian_hasGaussDiagram_iff :
    meridianPair.orientation = Surface.torusOrientation ∧
      (∀ t : ℝ, meridianPair.proj (0 : Fin 1) t = (Circle.exp t, 1)) ∧
      ∀ G : GaussDiagramB 1, meridianPair.HasGaussDiagram G ↔ G.arrows = 0 := by
  refine ⟨rfl, fun _ => rfl, fun G => ?_⟩
  have hreg : meridianPair.IsRegular := by
    refine ⟨fun i t => mfderiv_apply_one_ne_zero (mfderiv_torusMeridian_ne_zero t),
      fun i j k s t u _ _ => Or.inl rfl, fun i j s t _ hh => absurd rfl hh⟩
  rw [← no_crossings_iff
    (fun i s j t => meridianPair.proj i s = meridianPair.proj j t ∧
      meridianPair.height j t < meridianPair.height i s)
    (fun i s j t => IsPositivePair (meridianPair.orientation.toFun (meridianPair.proj i s))
      (meridianPair.tangent i s) (meridianPair.tangent j t))
    (fun i s j t _ _ _ _ h => lt_irrefl _ h.2) G]
  exact ⟨fun h => h.2, fun h => ⟨hreg, h⟩⟩

/-- A link whose projection is not regular has no Gauss diagram.  The knot `slowMeridianPair` in
the thickened torus lies over the curve `t ↦ (e^{i(t - sin t)}, 1)`, at the height
`1/2 + sin t / 4`: its projection runs once around the meridian, without crossing, but it is
stationary at the time `0`.  The diagram without arrows is not a Gauss diagram of it. -/
theorem slowMeridian_not_hasGaussDiagram :
    (∀ t : ℝ, slowMeridianPair.proj (0 : Fin 1) t = (Circle.exp (t - Real.sin t), 1) ∧
        slowMeridianPair.height (0 : Fin 1) t = 1 / 2 + Real.sin t / 4) ∧
      ¬ slowMeridianPair.HasGaussDiagram (emptyGauss 1) :=
  ⟨fun _ => ⟨rfl, rfl⟩, fun h => h.1.1 (0 : Fin 1) 0 mfderiv_slowMeridian_zero⟩

/-! ### Existence and uniqueness -/

/-- A link with a regular projection has a Gauss diagram. -/
theorem exists_hasGaussDiagram_of_isRegular (P : SurfaceLink) (h : P.IsRegular) :
    ∃ G : GaussDiagramB P.n, P.HasGaussDiagram G :=
  h.exists_hasGaussDiagram

/-- Two Gauss diagrams of one link differ by a renumbering of their arrows. -/
theorem hasGaussDiagram_iso (P : SurfaceLink) {G G' : GaussDiagramB P.n}
    (h : P.HasGaussDiagram G) (h' : P.HasGaussDiagram G') : G.Iso G' :=
  h.iso h'

/-- Two Gauss diagrams of one link have the same number of arrows and the same writhe. -/
theorem hasGaussDiagram_writhe_eq (P : SurfaceLink) {G G' : GaussDiagramB P.n}
    (h : P.HasGaussDiagram G) (h' : P.HasGaussDiagram G') :
    G.arrows = G'.arrows ∧ G.writhe = G'.writhe :=
  h.writhe_eq h'

/-! ### Mirror images and maps of surfaces -/

/-- Exchanging the heights mirrors the Gauss diagram.  Let a map of the surfaces, injective on the
projection of the link of `P` and orientation-preserving at its points, carry the projection of
each component of `P` to the projection of the component of `Q` with the same label, while the
order of the heights over every double point is reversed.  Then the mirror image of a Gauss
diagram of `P`, with the two ends of every arrow exchanged and every sign changed, is a Gauss
diagram of `Q`. -/
theorem hasGaussDiagram_mirror_of_flip {P Q : SurfaceLink} (h : P.n = Q.n) (g : P.S → Q.S)
    (hinj : ∀ i j s t, g (P.proj i s) = g (P.proj j t) → P.proj i s = P.proj j t)
    (ho : ∀ i t, P.orientation.PreservesAt Q.orientation g (P.proj i t))
    (hproj : ∀ i t, Q.proj (Fin.cast h i) t = g (P.proj i t))
    (hflip : ∀ i j s t, P.proj i s = P.proj j t →
      (Q.height (Fin.cast h j) t < Q.height (Fin.cast h i) s ↔ P.height i s < P.height j t))
    {G : GaussDiagramB P.n} (hG : P.HasGaussDiagram G) :
    Q.HasGaussDiagram (h ▸
      ({ arrows := G.arrows
         circle := fun i => (G.circle i).map fun e : Fin G.arrows × Bool => (e.1, !e.2)
         nodup := G.mirror.nodup
         mem_iff := G.mirror.mem_iff
         sign := fun a => -G.sign a } : GaussDiagramB P.n)) :=
  hG.of_flip h g hinj ho hproj hflip

/-- A diffeomorphism of product form keeps the Gauss diagram: if `f` is an orientation-preserving
diffeomorphism between the surfaces and `f × id` carries each component of the link of `P` to the
component of the link of `Q` with the same label, then the Gauss diagrams of `P` are Gauss
diagrams of `Q`. -/
theorem hasGaussDiagram_of_diffeomorph {P Q : SurfaceLink} (f : P.S ≃ₘ⟮P.model, Q.model⟯ Q.S)
    (h : P.n = Q.n) (hf : P.orientation.Preserves Q.orientation f)
    (hl : ∀ i t, Q.link (Fin.cast h i) t = (f (P.link i t).1, (P.link i t).2))
    {G : GaussDiagramB P.n} (hG : P.HasGaussDiagram G) : Q.HasGaussDiagram (h ▸ G) :=
  hG.of_diffeomorph f h hf hl

end SurfaceLink

end Virtual

namespace Diagram.PlaneDiagram

open Diagram.Example Knot GaussDiagramB

/-! ### Gauss diagrams of plane diagrams -/

/-- Every plane diagram has a Gauss diagram. -/
theorem exists_hasGaussDiagram {n : ℕ} (D : PlaneDiagram n) :
    ∃ G : GaussDiagramB n, D.HasGaussDiagram G := by
  obtain ⟨G, ends, θ, h⟩ := D.exists_gaussDiagram fun i s _ _ => D.localWrithe (D i s) = 1
  exact ⟨G, ends, θ, h⟩

/-- Two Gauss diagrams of one plane diagram differ by a renumbering of the arrows: a bijection
between the arrows that carries the cyclic word of each circle to that of the same circle and
keeps the signs. -/
theorem HasGaussDiagram.exists_equiv {n : ℕ} {D : PlaneDiagram n} {G G' : GaussDiagramB n}
    (h : D.HasGaussDiagram G) (h' : D.HasGaussDiagram G') :
    ∃ σ : Fin G.arrows ≃ Fin G'.arrows,
      (∀ i, (G.circle i).map (Prod.map σ id) = G'.circle i) ∧ ∀ a, G.sign a = G'.sign (σ a) :=
  GaussDiagramB.exists_equiv_of_crossings
    (cross := fun i s j t => D i s = D j t ∧ D.IsOver i s ∧ ¬ D.IsOver j t)
    (pos := fun i s _ _ => D.localWrithe (D i s) = 1) h h'

/-- The arrows of a Gauss diagram of a plane diagram are the crossings of the diagram, and the
sign of an arrow is the local writhe of its crossing: the arrows are mapped bijectively onto the
crossings, each arrow to a crossing whose local writhe is its sign. -/
theorem HasGaussDiagram.exists_bijOn_crossings {n : ℕ} {D : PlaneDiagram n} {G : GaussDiagramB n}
    (h : D.HasGaussDiagram G) :
    ∃ p : Fin G.arrows → EuclideanSpace ℝ (Fin 2),
      Set.BijOn p Set.univ D.crossings ∧ ∀ a, (G.sign a : ℤ) = D.localWrithe (p a) :=
  D.exists_bijOn_crossings_of_gaussDiagram G h

/-- A Gauss diagram of a plane diagram has one arrow for each crossing. -/
theorem HasGaussDiagram.arrows_eq_crossingNumber {n : ℕ} {D : PlaneDiagram n}
    {G : GaussDiagramB n} (h : D.HasGaussDiagram G) : G.arrows = D.crossingNumber :=
  (D.arrows_eq_crossingNumber_and_writhe_eq G h).1

/-- The sum of the signs of the arrows of a Gauss diagram of a plane diagram is the writhe of the
diagram. -/
theorem HasGaussDiagram.writhe_eq {n : ℕ} {D : PlaneDiagram n} {G : GaussDiagramB n}
    (h : D.HasGaussDiagram G) : G.writhe = D.writhe :=
  (D.arrows_eq_crossingNumber_and_writhe_eq G h).2

/-- The Gauss diagrams of a plane diagram without crossings, such as a round circle, are the
Gauss diagrams without arrows. -/
theorem hasGaussDiagram_iff_arrows_eq_zero {n : ℕ} (D : PlaneDiagram n) (hD : D.crossings = ∅)
    (G : GaussDiagramB n) : D.HasGaussDiagram G ↔ G.arrows = 0 := by
  constructor
  · intro h
    rw [h.arrows_eq_crossingNumber, crossingNumber, hD, Set.ncard_empty]
  · intro h0
    have hE : IsEmpty (Fin G.arrows × Bool) := by
      rw [h0]
      infer_instance
    refine ⟨fun _ => [], fun _ => 0, ?_, fun _ => List.Pairwise.nil, fun e => hE.elim e,
      fun a => hE.elim (a, false), ?_⟩
    · intro i
      induction G.circle i using Cycle.induction_on with
      | nil => rfl
      | cons e _ _ => exact hE.elim e
    · rintro i s j t - - - - ⟨h, ho, hu⟩
      have hmem : D i s ∈ D.crossings := D.mem_crossings h (D.not_sameParam_of_over ho hu)
      rw [hD] at hmem
      exact absurd hmem (Set.notMem_empty _)

/-- Exercise 1.8.5 (a) of the source: the Gauss diagram of the mirror image of a plane diagram is
the Gauss diagram with every arrow turned around and every sign changed. -/
theorem HasGaussDiagram.mirror {n : ℕ} {D : PlaneDiagram n} {G : GaussDiagramB n}
    (h : D.HasGaussDiagram G) :
    D.mirror.HasGaussDiagram
      { arrows := G.arrows
        circle := fun i => (G.circle i).map fun e : Fin G.arrows × Bool => (e.1, !e.2)
        nodup := G.mirror.nodup
        mem_iff := G.mirror.mem_iff
        sign := fun a => -G.sign a } :=
  D.gaussDiagram_mirror G h

/-- Exercise 1.8.5 (b) of the source: the Gauss diagram of the reverse of a plane diagram is the
Gauss diagram with every circle read backwards, the arrows and their signs being kept. -/
theorem HasGaussDiagram.reverse {n : ℕ} {D : PlaneDiagram n} {G : GaussDiagramB n}
    (h : D.HasGaussDiagram G) :
    D.reverse.HasGaussDiagram
      { arrows := G.arrows
        circle := fun i => (G.circle i).reverse
        nodup := G.reverse.nodup
        mem_iff := G.reverse.mem_iff
        sign := G.sign } :=
  D.gaussDiagram_reverse G h

/-- Between two circles of a Gauss diagram of a plane diagram the arrows balance: the signs of the
arrows from the circle `i` to another circle `j` have the same sum as the signs of the arrows from
`j` to `i`.  Both sums are the linking number of the two curves, counted once at the crossings
where the first passes over the second and once at those where it passes under. -/
theorem HasGaussDiagram.sum_sign_eq_sum_sign {n : ℕ} {D : PlaneDiagram n} {G : GaussDiagramB n}
    (h : D.HasGaussDiagram G) {i j : Fin n} (hij : i ≠ j) :
    (∑ a : Fin G.arrows,
        if tail a ∈ G.circle i ∧ head a ∈ G.circle j then (G.sign a : ℤ) else 0) =
      ∑ a : Fin G.arrows,
        if tail a ∈ G.circle j ∧ head a ∈ G.circle i then (G.sign a : ℤ) else 0 :=
  D.sum_sign_eq_sum_sign_of_gaussDiagram G h hij

/-- Not every Gauss diagram comes from a plane diagram.  Two circles joined by a single arrow, the
Gauss diagram of the virtual Hopf link in the thickened torus, is the Gauss diagram of no plane
diagram, whatever the sign of the arrow. -/
theorem not_hasGaussDiagram_arrowGauss (D : PlaneDiagram 2) (s : ℤˣ) :
    ¬ D.HasGaussDiagram (Virtual.SurfaceLink.arrowGauss s) := by
  intro h
  have key : ∀ s : ℤˣ,
      (∑ a : Fin (Virtual.SurfaceLink.arrowGauss s).arrows,
          if tail a ∈ (Virtual.SurfaceLink.arrowGauss s).circle 0 ∧
              head a ∈ (Virtual.SurfaceLink.arrowGauss s).circle 1 then
            ((Virtual.SurfaceLink.arrowGauss s).sign a : ℤ) else 0) ≠
        ∑ a : Fin (Virtual.SurfaceLink.arrowGauss s).arrows,
          if tail a ∈ (Virtual.SurfaceLink.arrowGauss s).circle 1 ∧
              head a ∈ (Virtual.SurfaceLink.arrowGauss s).circle 0 then
            ((Virtual.SurfaceLink.arrowGauss s).sign a : ℤ) else 0 := by
    decide
  exact key s (h.sum_sign_eq_sum_sign (i := 0) (j := 1) (by decide))

/-- The two notions of a Gauss diagram agree.  Let a link in a thickened oriented surface lie over
a plane diagram: an injective map of the plane into the surface that preserves orientation carries
the curves of the diagram to the projection of the link, and at every crossing the overcrossing
branch of the diagram is the higher branch of the link.  Then the link and the plane diagram have
the same Gauss diagrams. -/
theorem hasGaussDiagram_iff_surfaceLink {n : ℕ} (D : PlaneDiagram n) (P : Virtual.SurfaceLink)
    (h : n = P.n) (φ : EuclideanSpace ℝ (Fin 2) → P.S)
    (hinj : ∀ i j s t, φ (D i s) = φ (D j t) → D i s = D j t)
    (ho : ∀ i t, (Manifold.Orientation.euclidean 2).PreservesAt P.orientation φ (D i t))
    (hproj : ∀ i t, P.proj (Fin.cast h i) t = φ (D i t))
    (hover : ∀ i j s t, D i s = D j t → ¬ Diagram.SameParam i j s t →
      (D.IsOver i s ↔ P.height (Fin.cast h j) t < P.height (Fin.cast h i) s))
    (G : GaussDiagramB n) : P.HasGaussDiagram (h ▸ G) ↔ D.HasGaussDiagram G :=
  Virtual.SurfaceLink.gaussDiagram_iff_of_planeDiagram D P h φ hinj ho hproj hover G

/-- One arrow of sign `ε` on one circle. -/
abbrev kinkGauss (ε : ℤˣ) : GaussDiagramB 1 where
  arrows := 1
  circle := fun _ => ↑[tail (0 : Fin 1), head 0]
  sign := fun _ => ε
  nodup := by decide
  mem_iff := by decide

/-- The figure-eight curve `t ↦ (sin t, sin t * cos t)`, its branch at the parameter `0` passing
over its branch at the parameter `π`: a Gauss diagram of this plane diagram is one positive
arrow. -/
theorem exists_hasGaussDiagram_kink :
    ∃ D : PlaneDiagram 1, (∀ t, D 0 t = !₂[Real.sin t, Real.sin t * Real.cos t]) ∧
      (∀ s, D.IsOver 0 s ↔ Real.cos s = 1) ∧ D.HasGaussDiagram (kinkGauss 1) := by
  have hpi := Real.pi_pos
  refine ⟨kinkPlane, fun t => rfl, fun s => kinkPlane_isOver_iff 0 s, ?_⟩
  refine ⟨fun _ => [tail 0, head 0], fun e => if e.2 then Real.pi else 0, fun _ => rfl, ?_, ?_,
    ?_, ?_⟩
  · intro i
    simp [tail, head, hpi]
  · intro e
    by_cases h : e.2 <;> simp only [h, if_true, if_false, Bool.false_eq_true] <;>
      constructor <;> linarith
  · intro a i j _ _
    exact ⟨⟨kinkPlane_zero_eq_pi i j, kinkPlane_isOver_zero i, kinkPlane_not_isOver_pi j⟩,
      fun _ => localWrithe_kinkPlane_zero i, fun _ => rfl⟩
  · intro i s j t hs hs' ht ht' h
    obtain ⟨rfl, rfl⟩ := (kinkPlane_cross_iff_of_mem_Ico ⟨hs, hs'⟩ ⟨ht, ht'⟩).1 h
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst hi hj
    exact ⟨0, by simp [tail], by simp [head], by simp, by simp⟩

/-- The sign of the arrow is the local writhe of the crossing: for the figure-eight diagram, whose
crossing is positive, one arrow of sign `ε` is a Gauss diagram only if `ε = 1`. -/
theorem hasGaussDiagram_kink_iff {D : PlaneDiagram 1}
    (hD : ∀ t, D 0 t = !₂[Real.sin t, Real.sin t * Real.cos t])
    (hover : ∀ s, D.IsOver 0 s ↔ Real.cos s = 1) (ε : ℤˣ) :
    D.HasGaussDiagram (kinkGauss ε) ↔ ε = 1 := by
  constructor
  · rintro ⟨ends, θ, hc, -, hθ, harr, -⟩
    rw [eq_kinkPlane hD hover] at harr
    obtain ⟨hcr, hs⟩ := harr 0 0 0 ((kinkGauss ε).mem_of_circle_eq (hc 0) _)
      ((kinkGauss ε).mem_of_circle_eq (hc 0) _)
    have h0 : θ (0, false) = 0 :=
      ((kinkPlane_cross_iff_of_mem_Ico (hθ _) (hθ _)).1 hcr).1
    dsimp only at hs
    rw [h0, localWrithe_kinkPlane_zero] at hs
    exact hs.2 rfl
  · rintro rfl
    obtain ⟨D', hD', hover', h⟩ := exists_hasGaussDiagram_kink
    rwa [eq_kinkPlane hD hover, ← eq_kinkPlane hD' hover']

/-- Two arrows of sign `ε` on one circle, the head of each of them next after its tail. -/
abbrev lissajousGauss (ε : ℤˣ) : GaussDiagramB 1 where
  arrows := 2
  circle := fun _ => ↑[tail (0 : Fin 2), head 0, tail 1, head 1]
  sign := fun _ => ε
  nodup := by decide
  mem_iff := by decide

/-- Two negative arrows on one circle, the tail of each of them next after its head: the diagram
`lissajousGauss (-1)` with both arrows turned around. -/
abbrev lissajousGaussTurned : GaussDiagramB 1 where
  arrows := 2
  circle := fun _ => ↑[head (0 : Fin 2), tail 0, head 1, tail 1]
  sign := fun _ => -1
  nodup := by decide
  mem_iff := by decide

/-- The plane curve `t ↦ (sin t, cos 3t)` has two double points, over the parameters `π/6`, `5π/6`
and over `7π/6`, `11π/6`.  With the overcrossings of the knot `t ↦ (sin t, cos 3t, sin 2t)`, which
are the parameters of double points where `sin 2t` is positive, that is `π/6` and `7π/6`, both
crossings are negative, and a Gauss diagram of this plane diagram is: two negative arrows, the
head of each of them next after its tail. -/
theorem exists_hasGaussDiagram_lissajous :
    ∃ D : PlaneDiagram 1, (∀ t, D 0 t = !₂[Real.sin t, Real.cos (3 * t)]) ∧
      (∀ s, D.IsOver 0 s ↔ Real.cos s ^ 2 = 3 / 4 ∧ 0 < Real.sin s * Real.cos s) ∧
        D.HasGaussDiagram (lissajousGauss (-1)) := by
  have hpi := Real.pi_pos
  refine ⟨lissajousDiagram, lissajousDiagram_apply 0, lissajousDiagram_isOver_iff 0, ?_⟩
  have h1 : ∀ i j : Fin 1, lissajousDiagram i (Real.pi / 6) =
      lissajousDiagram j (5 * Real.pi / 6) ∧ lissajousDiagram.IsOver i (Real.pi / 6) ∧
        ¬ lissajousDiagram.IsOver j (5 * Real.pi / 6) := fun i j =>
    (lissajousDiagram_cross_iff_of_mem_Ico ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩).2 (Or.inl ⟨rfl, rfl⟩)
  have h2 : ∀ i j : Fin 1, lissajousDiagram i (7 * Real.pi / 6) =
      lissajousDiagram j (11 * Real.pi / 6) ∧ lissajousDiagram.IsOver i (7 * Real.pi / 6) ∧
        ¬ lissajousDiagram.IsOver j (11 * Real.pi / 6) := fun i j =>
    (lissajousDiagram_cross_iff_of_mem_Ico ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩).2 (Or.inr ⟨rfl, rfl⟩)
  refine ⟨fun _ => [tail 0, head 0, tail 1, head 1],
    fun e => if e.1 = 0 then (if e.2 then 5 * Real.pi / 6 else Real.pi / 6)
      else (if e.2 then 11 * Real.pi / 6 else 7 * Real.pi / 6), fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro i
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true, tail, head,
      if_true, if_false, Bool.false_eq_true, Fin.reduceEq]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> linarith
  · rintro ⟨a, b⟩
    fin_cases a <;> cases b <;>
      simp only [if_true, if_false, Bool.false_eq_true, Fin.reduceEq, Fin.zero_eta, Fin.mk_one,
        Fin.isValue] <;>
      constructor <;> linarith
  · intro a i j _ _
    fin_cases a
    · refine ⟨h1 i j, ?_⟩
      show (-1 : ℤˣ) = 1 ↔ lissajousDiagram.localWrithe (lissajousDiagram i (Real.pi / 6)) = 1
      rw [localWrithe_lissajousDiagram (h1 i j)]
      decide
    · refine ⟨h2 i j, ?_⟩
      show (-1 : ℤˣ) = 1 ↔
        lissajousDiagram.localWrithe (lissajousDiagram i (7 * Real.pi / 6)) = 1
      rw [localWrithe_lissajousDiagram (h2 i j)]
      decide
  · intro i s j t hs hs' ht ht' h
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst hi hj
    rcases (lissajousDiagram_cross_iff_of_mem_Ico ⟨hs, hs'⟩ ⟨ht, ht'⟩).1 h with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨0, by simp [tail], by simp [head], rfl, rfl⟩
    · exact ⟨1, by simp [tail], by simp [head], rfl, rfl⟩

/-- The signs of the arrows are the local writhes: for the Lissajous diagram, whose two crossings
are negative, the two arrows with sign `ε` form a Gauss diagram only if `ε = -1`. -/
theorem hasGaussDiagram_lissajous_iff {D : PlaneDiagram 1}
    (hD : ∀ t, D 0 t = !₂[Real.sin t, Real.cos (3 * t)])
    (hover : ∀ s, D.IsOver 0 s ↔ Real.cos s ^ 2 = 3 / 4 ∧ 0 < Real.sin s * Real.cos s)
    (ε : ℤˣ) : D.HasGaussDiagram (lissajousGauss ε) ↔ ε = -1 := by
  constructor
  · rintro ⟨ends, θ, hc, -, -, harr, -⟩
    rw [eq_lissajousDiagram hD hover] at harr
    obtain ⟨hcr, hs⟩ := harr 0 0 0 ((lissajousGauss ε).mem_of_circle_eq (hc 0) _)
      ((lissajousGauss ε).mem_of_circle_eq (hc 0) _)
    dsimp only at hs
    rw [localWrithe_lissajousDiagram hcr] at hs
    rcases Int.units_eq_one_or ε with h | h
    · exact absurd (hs.1 h) (by decide)
    · exact h
  · rintro rfl
    obtain ⟨D', hD', hover', h⟩ := exists_hasGaussDiagram_lissajous
    rwa [eq_lissajousDiagram hD hover, ← eq_lissajousDiagram hD' hover']

/-- The arrows point from the upper branch to the lower branch, and the circle is read in the
direction of the parameter: the Gauss diagram of the Lissajous diagram with both arrows turned
around, which is also that diagram read backwards, is not a Gauss diagram of it, whatever the
numbering of the arrows. -/
theorem not_hasGaussDiagram_lissajous_turned {D : PlaneDiagram 1}
    (hD : ∀ t, D 0 t = !₂[Real.sin t, Real.cos (3 * t)])
    (hover : ∀ s, D.IsOver 0 s ↔ Real.cos s ^ 2 = 3 / 4 ∧ 0 < Real.sin s * Real.cos s) :
    ¬ D.HasGaussDiagram lissajousGaussTurned := by
  rintro ⟨ends, θ, hc, hord, hθ, harr, -⟩
  rw [eq_lissajousDiagram hD hover] at harr
  have hlt : ∀ a : Fin 2, θ (a, false) < θ (a, true) := fun a =>
    lissajousDiagram_lt_of_cross (hθ _) (hθ _)
      (harr a 0 0 (lissajousGaussTurned.mem_of_circle_eq (hc 0) _)
        (lissajousGaussTurned.mem_of_circle_eq (hc 0) _)).1
  rcases rel_or_rel_of_cycle_eq
    (show (↑[head (0 : Fin 2), tail 0, head 1, tail 1] : Cycle (Fin 2 × Bool)) = ↑(ends 0)
      from hc 0) (hord 0) with h | h
  · exact absurd h (not_lt.2 (hlt 0).le)
  · exact absurd h (not_lt.2 (hlt 1).le)

/-- Every Gauss diagram of the Lissajous diagram has two arrows, one for each crossing. -/
theorem HasGaussDiagram.arrows_lissajous {D : PlaneDiagram 1}
    (hD : ∀ t, D 0 t = !₂[Real.sin t, Real.cos (3 * t)])
    (hover : ∀ s, D.IsOver 0 s ↔ Real.cos s ^ 2 = 3 / 4 ∧ 0 < Real.sin s * Real.cos s)
    {G : GaussDiagramB 1} (h : D.HasGaussDiagram G) : G.arrows = 2 := by
  obtain ⟨σ, -⟩ := h.exists_equiv ((hasGaussDiagram_lissajous_iff hD hover (-1)).2 rfl)
  have h2 : G.arrows = (lissajousGauss (-1)).arrows := by simpa using Fintype.card_congr σ
  exact h2

/-! ### Two circles that cross twice -/

section TwoCircles

open Diagram.PlaneExample

/-- Two circles joined by two arrows from the second circle to the first, of signs `ε₀` and
`ε₁`. -/
abbrev stackedGauss (ε₀ ε₁ : ℤˣ) : GaussDiagramB 2 where
  arrows := 2
  circle := ![(↑[head (0 : Fin 2), head 1] : Cycle (Fin 2 × Bool)), ↑[tail (0 : Fin 2), tail 1]]
  sign := ![ε₀, ε₁]
  nodup := by decide
  mem_iff := by decide

/-- Two circles joined by an arrow of sign `ε₀` from the first circle to the second and an arrow
of sign `ε₁` from the second circle to the first. -/
abbrev claspGauss (ε₀ ε₁ : ℤˣ) : GaussDiagramB 2 where
  arrows := 2
  circle := ![(↑[tail (0 : Fin 2), head 1] : Cycle (Fin 2 × Bool)), ↑[head (0 : Fin 2), tail 1]]
  sign := ![ε₀, ε₁]
  nodup := by decide
  mem_iff := by decide

/-- Two unit circles with centres `(0, 0)` and `(1, 0)`, both run counterclockwise, cross at the
points `(1/2, √3/2)` and `(1/2, -√3/2)`; the first circle passes through the upper point at the
parameter `π/3` and through the lower point at `5π/3`, the second circle at `2π/3` and at `4π/3`.
Let the second circle pass over the first at both crossings.  Then the upper crossing is negative
and the lower crossing is positive, and the Gauss diagrams of this plane diagram with two arrows
from the second circle to the first are those whose two arrows have opposite signs, whichever of
them is numbered first. -/
theorem hasGaussDiagram_stacked_iff {D : PlaneDiagram 2}
    (hD : ∀ i t, D i t = !₂[(i : ℝ) + Real.cos t, Real.sin t])
    (ho : D.IsOver 1 (2 * Real.pi / 3)) (ho' : D.IsOver 1 (4 * Real.pi / 3)) (ε₀ ε₁ : ℤˣ) :
    D.HasGaussDiagram (stackedGauss ε₀ ε₁) ↔ ε₀ * ε₁ = -1 := by
  have hpi := Real.pi_pos
  obtain ⟨hu, hw⟩ := localWrithe_upper_of_overlapping hD ho
  obtain ⟨hu', hw'⟩ := localWrithe_lower_of_overlapping hD ho'
  have e1 := zero_apply_pi_div_three hD
  have e2 := zero_apply_five_pi_div_three hD
  have e3 := one_apply_two_pi_div_three hD
  have e4 := one_apply_four_pi_div_three hD
  have hk2 : ∀ k a : Fin 2, a = k ∨ a = k + 1 := by decide
  have hkne : ∀ k : Fin 2, k + 1 ≠ k := by decide
  -- the Gauss diagram in which the arrow `k` is the upper crossing
  have key : ∀ (k : Fin 2) (ε₀ ε₁ : ℤˣ), (stackedGauss ε₀ ε₁).sign k = -1 →
      (stackedGauss ε₀ ε₁).sign (k + 1) = 1 → D.HasGaussDiagram (stackedGauss ε₀ ε₁) := by
    intro k ε₀ ε₁ hk hk'
    refine ⟨fun i => ![[head k, head (k + 1)], [tail k, tail (k + 1)]] i,
      fun e => if e.1 = k then (if e.2 then Real.pi / 3 else 2 * Real.pi / 3)
        else (if e.2 then 5 * Real.pi / 3 else 4 * Real.pi / 3), ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      fin_cases k <;> fin_cases i
      · rfl
      · rfl
      · show (↑[head (0 : Fin 2), head 1] : Cycle (Fin 2 × Bool)) =
          (↑[head (1 : Fin 2), head (1 + 1)] : Cycle (Fin 2 × Bool))
        decide
      · show (↑[tail (0 : Fin 2), tail 1] : Cycle (Fin 2 × Bool)) =
          (↑[tail (1 : Fin 2), tail (1 + 1)] : Cycle (Fin 2 × Bool))
        decide
    · intro i
      fin_cases i
      · simp only [Fin.zero_eta, Matrix.cons_val_zero, List.pairwise_cons, List.mem_cons,
          List.not_mem_nil, or_false, forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff,
          implies_true, head, if_true, hkne k, if_false]
        linarith
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, List.pairwise_cons,
          List.mem_cons, List.not_mem_nil, or_false, forall_eq, List.Pairwise.nil, and_true,
          IsEmpty.forall_iff, implies_true, tail, if_true, hkne k, if_false,
          Bool.false_eq_true]
        linarith
    · rintro ⟨a, b⟩
      dsimp only
      split_ifs <;> constructor <;> linarith
    · intro a i j hi hj
      have hi1 : i = 1 := by
        rcases (eq_or_ne i 0).imp_right (Fin.eq_one_of_ne_zero i) with rfl | rfl
        · simp [head] at hi
        · rfl
      have hj0 : j = 0 := by
        rcases (eq_or_ne j 0).imp_right (Fin.eq_one_of_ne_zero j) with rfl | rfl
        · rfl
        · simp [tail] at hj
      subst hi1 hj0
      rcases hk2 k a with rfl | rfl
      · simp only [if_true, Bool.false_eq_true, if_false]
        refine ⟨⟨e3.trans e1.symm, ho, hu⟩, ?_⟩
        show (stackedGauss ε₀ ε₁).sign _ = 1 ↔ _
        rw [hk, e3, hw]
        decide
      · simp only [hkne k, if_true, Bool.false_eq_true, if_false]
        refine ⟨⟨e4.trans e2.symm, ho', hu'⟩, ?_⟩
        show (stackedGauss ε₀ ε₁).sign (k + 1) = 1 ↔ _
        rw [hk', e4, hw']
        exact ⟨fun _ => rfl, fun _ => rfl⟩
    · intro i s j t hs hs' ht ht' h
      rcases (cross_iff_of_overlapping hD ⟨hs, hs'⟩ ⟨ht, ht'⟩).1 h with
        ⟨rfl, rfl, rfl, rfl, h0⟩ | ⟨rfl, rfl, rfl, rfl, -⟩ | ⟨rfl, rfl, rfl, rfl, h0⟩ |
        ⟨rfl, rfl, rfl, rfl, -⟩
      · exact absurd h0 hu
      · exact ⟨k, by simp [tail], by simp [head], by simp, by simp⟩
      · exact absurd h0 hu'
      · exact ⟨k + 1, by simp [tail], by simp [head], by simp [hkne k], by simp [hkne k]⟩
  constructor
  · intro h
    have hwr := h.writhe_eq.trans (key 0 (-1) 1 rfl rfl).writhe_eq.symm
    rcases Int.units_eq_one_or ε₀ with rfl | rfl <;> rcases Int.units_eq_one_or ε₁ with rfl | rfl
    · exact absurd hwr (by decide)
    · rfl
    · rfl
    · exact absurd hwr (by decide)
  · intro h
    rcases Int.units_eq_one_or ε₀ with rfl | rfl <;> rcases Int.units_eq_one_or ε₁ with rfl | rfl
    · exact absurd h (by decide)
    · exact key 1 1 (-1) rfl rfl
    · exact key 0 (-1) 1 rfl rfl
    · exact absurd h (by decide)

/-- The arrows point from the upper branch to the lower branch: when the second of the two
circles passes over the first at both crossings, every arrow of every Gauss diagram of the plane
diagram has its tail on the second circle and its head on the first. -/
theorem HasGaussDiagram.tail_mem_of_stacked {D : PlaneDiagram 2}
    (hD : ∀ i t, D i t = !₂[(i : ℝ) + Real.cos t, Real.sin t])
    (ho : D.IsOver 1 (2 * Real.pi / 3)) (ho' : D.IsOver 1 (4 * Real.pi / 3))
    {G : GaussDiagramB 2} (h : D.HasGaussDiagram G) (a : Fin G.arrows) :
    tail a ∈ G.circle 1 ∧ head a ∈ G.circle 0 := by
  obtain ⟨hu, -⟩ := localWrithe_upper_of_overlapping hD ho
  obtain ⟨hu', -⟩ := localWrithe_lower_of_overlapping hD ho'
  obtain ⟨ends, θ, hc, -, hθ, harr, -⟩ := h
  obtain ⟨i, hi, -⟩ := G.exists_unique_list_of_circle_eq hc (a, false)
  obtain ⟨j, hj, -⟩ := G.exists_unique_list_of_circle_eq hc (a, true)
  obtain ⟨hcr, -⟩ := harr a i j hi hj
  rcases (cross_iff_of_overlapping hD (hθ _) (hθ _)).1 hcr with
    ⟨-, -, -, -, h0⟩ | ⟨rfl, -, rfl, -, -⟩ | ⟨-, -, -, -, h0⟩ | ⟨rfl, -, rfl, -, -⟩
  · exact absurd h0 hu
  · exact ⟨by rw [hc 1]; exact Cycle.mem_coe_iff.2 hi, by rw [hc 0]; exact Cycle.mem_coe_iff.2 hj⟩
  · exact absurd h0 hu'
  · exact ⟨by rw [hc 1]; exact Cycle.mem_coe_iff.2 hi, by rw [hc 0]; exact Cycle.mem_coe_iff.2 hj⟩

/-- Such a diagram exists: the diagram `t ↦ (i + cos t, sin t)`, `i = 0, 1`, of two unit circles,
the second passing over the first at both crossings, has the Gauss diagram with two arrows from
the second circle to the first, a negative one for the upper crossing and a positive one for the
lower crossing.  It has no Gauss diagram with an arrow from the first circle to the second. -/
theorem exists_hasGaussDiagram_stacked :
    ∃ D : PlaneDiagram 2, (∀ i t, D i t = !₂[(i : ℝ) + Real.cos t, Real.sin t]) ∧
      D.IsOver 1 (2 * Real.pi / 3) ∧ D.IsOver 1 (4 * Real.pi / 3) ∧
      D.HasGaussDiagram (stackedGauss (-1) 1) ∧
      ∀ ε₀ ε₁, ¬ D.HasGaussDiagram (claspGauss ε₀ ε₁) := by
  refine ⟨stackedCircles, stackedCircles_apply, stackedCircles_isOver.1, stackedCircles_isOver.2,
    (hasGaussDiagram_stacked_iff stackedCircles_apply stackedCircles_isOver.1
      stackedCircles_isOver.2 (-1) 1).2 (by decide), fun ε₀ ε₁ h => ?_⟩
  have h1 : tail (0 : Fin 2) ∈ (↑[head (0 : Fin 2), tail 1] : Cycle (Fin 2 × Bool)) :=
    (h.tail_mem_of_stacked stackedCircles_apply stackedCircles_isOver.1
      stackedCircles_isOver.2 0).1
  exact absurd h1 (by decide)

/-- The same two circles, linked: let the first circle pass over the second at the upper crossing
and the second over the first at the lower crossing.  Then both crossings are positive, and the
Gauss diagrams of this plane diagram with one arrow from the first circle to the second and one
arrow back are those whose two arrows are positive. -/
theorem hasGaussDiagram_clasp_iff {D : PlaneDiagram 2}
    (hD : ∀ i t, D i t = !₂[(i : ℝ) + Real.cos t, Real.sin t])
    (ho : D.IsOver 0 (Real.pi / 3)) (ho' : D.IsOver 1 (4 * Real.pi / 3)) (ε₀ ε₁ : ℤˣ) :
    D.HasGaussDiagram (claspGauss ε₀ ε₁) ↔ ε₀ = 1 ∧ ε₁ = 1 := by
  have hpi := Real.pi_pos
  obtain ⟨hu, hw⟩ := localWrithe_upper_of_zero_over hD ho
  obtain ⟨hu', hw'⟩ := localWrithe_lower_of_overlapping hD ho'
  have e1 := zero_apply_pi_div_three hD
  have e2 := zero_apply_five_pi_div_three hD
  have e3 := one_apply_two_pi_div_three hD
  have e4 := one_apply_four_pi_div_three hD
  have h0 : D.HasGaussDiagram (claspGauss 1 1) := by
    refine ⟨fun i => ![[tail 0, head 1], [head 0, tail 1]] i,
      fun e => if e.1 = 0 then (if e.2 then 2 * Real.pi / 3 else Real.pi / 3)
        else (if e.2 then 5 * Real.pi / 3 else 4 * Real.pi / 3), ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> rfl
    · intro i
      fin_cases i
      · simp only [Fin.zero_eta, Matrix.cons_val_zero, List.pairwise_cons, List.mem_cons,
          List.not_mem_nil, or_false, forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff,
          implies_true, head, tail, if_true, if_false, Bool.false_eq_true, Fin.reduceEq]
        linarith
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, List.pairwise_cons,
          List.mem_cons, List.not_mem_nil, or_false, forall_eq, List.Pairwise.nil, and_true,
          IsEmpty.forall_iff, implies_true, head, tail, if_true, if_false, Bool.false_eq_true,
          Fin.reduceEq]
        linarith
    · rintro ⟨a, b⟩
      dsimp only
      split_ifs <;> constructor <;> linarith
    · intro a i j hi hj
      rcases (eq_or_ne a 0).imp_right (Fin.eq_one_of_ne_zero a) with rfl | rfl
      · have hi0 : i = 0 := by
          rcases (eq_or_ne i 0).imp_right (Fin.eq_one_of_ne_zero i) with rfl | rfl
          · rfl
          · simp [head, tail] at hi
        have hj1 : j = 1 := by
          rcases (eq_or_ne j 0).imp_right (Fin.eq_one_of_ne_zero j) with rfl | rfl
          · simp [head, tail] at hj
          · rfl
        subst hi0 hj1
        simp only [if_true, Bool.false_eq_true, if_false]
        refine ⟨⟨e1.trans e3.symm, ho, hu⟩, ?_⟩
        rw [e1, hw]
        exact ⟨fun _ => rfl, fun _ => rfl⟩
      · have hi1 : i = 1 := by
          rcases (eq_or_ne i 0).imp_right (Fin.eq_one_of_ne_zero i) with rfl | rfl
          · simp [head, tail] at hi
          · rfl
        have hj0 : j = 0 := by
          rcases (eq_or_ne j 0).imp_right (Fin.eq_one_of_ne_zero j) with rfl | rfl
          · rfl
          · simp [head, tail] at hj
        subst hi1 hj0
        simp only [if_true, Bool.false_eq_true, if_false, Fin.reduceEq]
        refine ⟨⟨e4.trans e2.symm, ho', hu'⟩, ?_⟩
        rw [e4, hw']
        exact ⟨fun _ => rfl, fun _ => rfl⟩
    · intro i s j t hs hs' ht ht' h
      rcases (cross_iff_of_overlapping hD ⟨hs, hs'⟩ ⟨ht, ht'⟩).1 h with
        ⟨rfl, rfl, rfl, rfl, -⟩ | ⟨rfl, rfl, rfl, rfl, h0⟩ | ⟨rfl, rfl, rfl, rfl, h0⟩ |
        ⟨rfl, rfl, rfl, rfl, -⟩
      · exact ⟨0, by simp [tail], by simp [head], by simp, by simp⟩
      · exact absurd h0 hu
      · exact absurd h0 hu'
      · exact ⟨1, by simp [tail], by simp [head], by simp, by simp⟩
  constructor
  · intro h
    obtain ⟨σ, -, hσ⟩ := h.exists_equiv h0
    have h1 : ∀ b : Fin 2, (claspGauss 1 1).sign b = 1 := by decide
    exact ⟨(hσ 0).trans (h1 _), (hσ 1).trans (h1 _)⟩
  · rintro ⟨rfl, rfl⟩
    exact h0

/-- Such a diagram exists: the diagram `t ↦ (i + cos t, sin t)`, `i = 0, 1`, of two unit circles,
the first passing over the second at the upper crossing and under it at the lower crossing, has
the Gauss diagram with a positive arrow from the first circle to the second and a positive arrow
back.  Two arrows from the second circle to the first are not a Gauss diagram of it, whatever
their signs. -/
theorem exists_hasGaussDiagram_clasp :
    ∃ D : PlaneDiagram 2, (∀ i t, D i t = !₂[(i : ℝ) + Real.cos t, Real.sin t]) ∧
      D.IsOver 0 (Real.pi / 3) ∧ D.IsOver 1 (4 * Real.pi / 3) ∧
      D.HasGaussDiagram (claspGauss 1 1) ∧
      ∀ ε₀ ε₁, ¬ D.HasGaussDiagram (stackedGauss ε₀ ε₁) := by
  have hpi := Real.pi_pos
  have h3 : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  let D : PlaneDiagram 2 :=
    { toFun := PlaneCurve.crossedCircles
      contDiff' := PlaneCurve.contDiff_crossedCircles
      periodic' := PlaneCurve.periodic_crossedCircles
      deriv_ne_zero' := PlaneCurve.deriv_crossedCircles_ne_zero
      transversal' := PlaneCurve.transversal_crossedCircles
      no_triple' := PlaneCurve.no_triple_crossedCircles
      IsOver := PlaneCurve.crossedOver (-1)
      isOver_periodic' := PlaneCurve.crossedOver_periodic (-1)
      isOver_crossing' := PlaneCurve.crossedOver_crossing (-1)
      isOver_xor' := PlaneCurve.crossedOver_xor (neg_ne_zero.2 one_ne_zero) }
  have hD : ∀ i t, D i t = !₂[(i : ℝ) + Real.cos t, Real.sin t] := fun i t => by
    show PlaneCurve.circleAt ((i : ℕ) : ℝ) 0 t = _
    rw [PlaneCurve.circleAt, zero_add]
  have ho : D.IsOver 0 (Real.pi / 3) := by
    show PlaneCurve.crossedOver (-1) 0 (Real.pi / 3)
    unfold PlaneCurve.crossedOver
    rw [Real.cos_pi_div_three, Real.sin_pi_div_three]
    constructor <;> norm_num
  have ho' : D.IsOver 1 (4 * Real.pi / 3) := by
    have h43 : 4 * Real.pi / 3 = Real.pi / 3 + Real.pi := by ring
    show PlaneCurve.crossedOver (-1) 1 (4 * Real.pi / 3)
    unfold PlaneCurve.crossedOver
    rw [h43, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_three, Real.sin_pi_div_three]
    constructor <;> norm_num
  refine ⟨D, hD, ho, ho', (hasGaussDiagram_clasp_iff hD ho ho' 1 1).2 ⟨rfl, rfl⟩,
    fun ε₀ ε₁ h => ?_⟩
  obtain ⟨σ, hσ, -⟩ := h.exists_equiv ((hasGaussDiagram_clasp_iff hD ho ho' 1 1).2 ⟨rfl, rfl⟩)
  have h1 : tail (0 : Fin 2) ∈ ((stackedGauss ε₀ ε₁).circle 0).map (Prod.map σ id) := by
    rw [hσ 0]
    decide
  simp [tail, head] at h1

end TwoCircles

end Diagram.PlaneDiagram

namespace Virtual.SurfaceLink

open scoped Manifold ContDiff
open Virtual.Witnesses Knot

/-! ### Links of Euclidean space seen in the thickened torus -/

/-- A link of `ℝ³` seen in the thickened torus has the Gauss diagrams of its plane diagram.  The
link `L`, with at least one component, is moved into the thickened torus `torusLift L`: the torus
`Circle × Circle` carries its standard orientation, the point `(x, y, z)` of the link lies over
the point `(e^{i 2 arctan x}, e^{i 2 arctan y})` of the torus, at the height
`1/2 + arctan z / π`; so the plane of the first two coordinates is wrapped around the torus,
keeping its orientation, and higher points stay higher.  If the plane diagram `D` is the vertical
projection of `L`, then the Gauss diagrams of the moved link, in the sense of links in thickened
surfaces, are the Gauss diagrams of `D`: the same arrows, with the same directions and the same
signs. -/
theorem torusLift_hasGaussDiagram_iff {n : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (n + 1))
    (D : Diagram.PlaneDiagram (n + 1)) (hD : D.IsProjectionOf L) :
    (torusLift L).orientation = Surface.torusOrientation ∧
      (∀ (i : Fin (n + 1)) (t : ℝ),
        (torusLift L).proj i t =
            (Circle.exp (2 * Real.arctan (L i t 0)), Circle.exp (2 * Real.arctan (L i t 1))) ∧
          (torusLift L).height i t = 1 / 2 + Real.arctan (L i t 2) / Real.pi) ∧
      ∀ G : GaussDiagramB (n + 1), (torusLift L).HasGaussDiagram G ↔ D.HasGaussDiagram G :=
  ⟨rfl, fun _ _ => ⟨rfl, rfl⟩, fun G => torusLift_gaussDiagram_iff L D hD G⟩

/-- Every plane diagram with at least one component is realised in a thickened surface: there is
a link in a thickened surface, with the same number of components, whose Gauss diagrams are the
Gauss diagrams of the plane diagram. -/
theorem exists_surfaceLink_hasGaussDiagram_iff {n : ℕ} (D : Diagram.PlaneDiagram (n + 1)) :
    ∃ (P : SurfaceLink) (h : n + 1 = P.n), ∀ G : GaussDiagramB (n + 1),
      P.HasGaussDiagram (h ▸ G) ↔ D.HasGaussDiagram G := by
  obtain ⟨L, hL⟩ := D.exists_isProjectionOf
  exact ⟨torusLift L, rfl, fun G => torusLift_gaussDiagram_iff L D hL G⟩

/-- The knot `t ↦ (sin t, cos 3t, sin 2t)` of `ℝ³` seen in the thickened torus: a knot in the
thickened torus, with its standard orientation, that lies over the curve
`t ↦ (e^{i 2 arctan (sin t)}, e^{i 2 arctan (cos 3t)})` at the height `1/2 + arctan (sin 2t) / π`.
Its projection to the torus has two crossings, both negative: two arrows of sign `ε` on one
circle, the head of each of them next after its tail, form a Gauss diagram of it exactly if
`ε = -1`, as for the plane diagram of the knot. -/
theorem exists_torusLift_hasGaussDiagram_lissajous :
    ∃ L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      (torusLift L).orientation = Surface.torusOrientation ∧
        (∀ t : ℝ, (torusLift L).proj (0 : Fin 1) t =
            (Circle.exp (2 * Real.arctan (Real.sin t)),
              Circle.exp (2 * Real.arctan (Real.cos (3 * t)))) ∧
          (torusLift L).height (0 : Fin 1) t =
            1 / 2 + Real.arctan (Real.sin (2 * t)) / Real.pi) ∧
        ∀ ε : ℤˣ, (torusLift L).HasGaussDiagram (Diagram.PlaneDiagram.lissajousGauss ε) ↔
          ε = -1 :=
  ⟨lissajous, rfl, fun _ => ⟨rfl, rfl⟩, fun ε =>
    (torusLift_gaussDiagram_iff lissajous lissajousDiagram
      (Diagram.PlaneDiagram.isProjectionOf_ofLink lissajous _ _ _) _).trans
      (Diagram.PlaneDiagram.hasGaussDiagram_lissajous_iff (lissajousDiagram_apply 0)
        (lissajousDiagram_isOver_iff 0) ε)⟩


/-! ### The orientation of the surface -/

/-- The signs of the crossings are read off with the orientation of the surface.  Let `f` be an
orientation-reversing diffeomorphism from the surface of `P` onto the surface of `Q` such that
`f × id` carries each component of the link of `P` to the component of the link of `Q` with the
same label.  Then the projections of `P` and `Q` have the same number of crossings, and the
writhes, the sums of the signs of the crossings, are opposite: every crossing changes its
sign. -/
theorem hasGaussDiagram_writhe_eq_neg_of_reverses {P Q : SurfaceLink}
    (f : P.S ≃ₘ⟮P.model, Q.model⟯ Q.S) (h : P.n = Q.n)
    (hf : P.orientation.Reverses Q.orientation f)
    (hl : ∀ i t, Q.link (Fin.cast h i) t = (f (P.link i t).1, (P.link i t).2))
    {G : GaussDiagramB P.n} {G' : GaussDiagramB Q.n} (hG : P.HasGaussDiagram G)
    (hG' : Q.HasGaussDiagram G') : G'.arrows = G.arrows ∧ G'.writhe = -G.writhe :=
  hG.writhe_eq_neg_of_reverses f h hf hl hG'

/-- The virtual Hopf link in the torus with the reversed orientation.  The pair
`hopfPair.reverseSurface` is the torus `Circle × Circle` with the opposite of its standard
orientation, and the same link as before: the meridian `t ↦ (e^{it}, 1)` at height `2/3` over the
longitude `t ↦ (1, e^{it})` at height `1/3`.  Its Gauss diagram is again one arrow from the circle
of the meridian to the circle of the longitude, but the sign of the arrow is now `-1`: the
direction of the meridian followed by the direction of the longitude is a negative frame for the
reversed orientation. -/
theorem hopf_reversed_hasGaussDiagram_iff (s : ℤˣ) :
    hopfPair.reverseSurface.orientation = -Surface.torusOrientation ∧
      (∀ t : ℝ, hopfPair.reverseSurface.proj (0 : Fin 2) t = (Circle.exp t, 1) ∧
        hopfPair.reverseSurface.height (0 : Fin 2) t = 2 / 3) ∧
      (∀ t : ℝ, hopfPair.reverseSurface.proj (1 : Fin 2) t = (1, Circle.exp t) ∧
        hopfPair.reverseSurface.height (1 : Fin 2) t = 1 / 3) ∧
      (hopfPair.reverseSurface.HasGaussDiagram (arrowGauss s) ↔ s = -1) := by
  refine ⟨rfl, fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, fun h => ?_, ?_⟩
  · obtain ⟨σ, -, h2⟩ := h.exists_equiv hopfPair_reverseSurface_hasGaussDiagram
    exact h2 0
  · rintro rfl
    exact hopfPair_reverseSurface_hasGaussDiagram

end Virtual.SurfaceLink

namespace Virtual

open Module

/-! ### Positive pairs of vectors -/

section PositivePair

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The rule of signs in coordinates: for the orientation given by a basis `b` of a plane, the
pair `(u, v)` is positive exactly if its determinant in the basis `b` is positive.  So the basis
itself is a positive pair. -/
theorem isPositivePair_basis_iff (b : Basis (Fin 2) ℝ V) (u v : V) :
    (IsPositivePair b.orientation u v ↔ 0 < b.det ![u, v]) ∧
      IsPositivePair b.orientation (b 0) (b 1) := by
  have h := positivePair_basis_orientation_iff b
  refine ⟨h u v, (h (b 0) (b 1)).2 ?_⟩
  have e : ![b 0, b 1] = ⇑b := funext fun k => by fin_cases k <;> rfl
  rw [e, Basis.det_self]
  exact one_pos

/-- A positive pair of vectors of an oriented plane is linearly independent, and the same two
vectors in the other order are not a positive pair: the sign of a crossing depends on which of
the two branches is the upper one. -/
theorem IsPositivePair.linearIndependent {o : Orientation ℝ V (Fin 2)} {u v : V}
    (h : IsPositivePair o u v) : LinearIndependent ℝ ![u, v] ∧ ¬ IsPositivePair o v u :=
  ⟨linearIndependent_of_positivePair rfl o u v h, not_positivePair_swap rfl o u v h⟩

/-- Two linearly independent vectors of an oriented plane form a positive pair in one of their
two orders: every transversal crossing has a sign. -/
theorem isPositivePair_or_swap (hV : finrank ℝ V = 2) (o : Orientation ℝ V (Fin 2)) {u v : V}
    (hli : LinearIndependent ℝ ![u, v]) : IsPositivePair o u v ∨ IsPositivePair o v u :=
  positivePair_or_swap rfl hV o u v hli

/-- The positive pairs of the opposite orientation are the positive pairs of the orientation in
the other order: reversing the orientation of the surface changes the sign of every crossing. -/
theorem isPositivePair_neg_orientation_iff (o : Orientation ℝ V (Fin 2)) (u v : V) :
    IsPositivePair (-o) u v ↔ IsPositivePair o v u :=
  positivePair_neg_iff rfl o u v

end PositivePair

end Virtual
