/-
Tests for the Gauss diagram of a plane knot diagram.
-/
import Canon.Virtual.KnotGaussDiagram
import Canon.Virtual.GaussDiagramOf.Sanity

/-!
# Tests for the Gauss diagram of a knot diagram

* `Diagram.PlaneDiagram.HasKnotGaussDiagram` agrees with `Diagram.PlaneDiagram.HasGaussDiagram`,
  the relation for link diagrams, in the case of one circle.
* Every plane knot diagram has a Gauss diagram, and two Gauss diagrams of one knot diagram differ
  by a renumbering of the arrows.  The arrows correspond to the crossings and the signs to the
  local writhes, so the number of arrows is the crossing number and the sum of the signs is the
  writhe; a knot diagram without crossings has the Gauss diagrams without arrows.
* The figure-eight curve `t ↦ (sin t, sin t * cos t)`, with the branch at the parameter `0` above:
  its Gauss diagram is one positive arrow, not one negative arrow.
* The Lissajous curve `t ↦ (sin t, cos 3t)` with the overcrossings of the knot
  `t ↦ (sin t, cos 3t, sin 2t)`: its Gauss diagram is two negative arrows, the head of each next
  after its tail; not two positive arrows, and not the diagram with both arrows turned around.
  Each of its Gauss diagrams has two arrows.
* The Gauss diagram of the mirror image has every arrow turned around and every sign changed; the
  Gauss diagram of the reverse is read backwards.
-/

namespace Diagram.KnotGaussDiagramSanity

open Diagram.PlaneDiagram GaussDiagramB

/-- The Gauss diagrams of a plane knot diagram are its Gauss diagrams as a plane diagram of a
link with one component. -/
theorem hasKnotGaussDiagram_iff (D : PlaneDiagram 1) (G : GaussDiagramB 1) :
    D.HasKnotGaussDiagram G ↔ D.HasGaussDiagram G := by
  constructor
  · rintro ⟨ends, θ, hc, hp, hθ, harr, hall⟩
    refine ⟨fun _ => ends, θ, fun i => ?_, fun _ => hp, hθ, fun a i j _ _ => ?_,
      fun i s j t hs hs' ht ht' hcr => ?_⟩
    · rw [Fin.fin_one_eq_zero i]
      exact hc
    · rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]
      obtain ⟨h1, h2, h3, h4⟩ := harr a
      exact ⟨⟨h1, h2, h3⟩, h4⟩
    · rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j] at hcr
      obtain ⟨a, ha, ha'⟩ := hall s t hs hs' ht ht' hcr.1 hcr.2.1 hcr.2.2
      exact ⟨a, G.mem_of_circle_eq hc _, G.mem_of_circle_eq hc _, ha, ha'⟩
  · rintro ⟨ends, θ, hc, hp, hθ, harr, hall⟩
    refine ⟨ends 0, θ, hc 0, hp 0, hθ, fun a => ?_, fun s t hs hs' ht ht' h1 h2 h3 => ?_⟩
    · obtain ⟨⟨h1, h2, h3⟩, h4⟩ := harr a 0 0 (G.mem_of_circle_eq (hc 0) _)
        (G.mem_of_circle_eq (hc 0) _)
      exact ⟨h1, h2, h3, h4⟩
    · obtain ⟨a, -, -, ha, ha'⟩ := hall 0 s 0 t hs hs' ht ht' ⟨h1, h2, h3⟩
      exact ⟨a, ha, ha'⟩

/-! ### Gauss diagrams used in the tests -/

/-- One arrow of sign `ε` on the circle. -/
abbrev oneArrow (ε : ℤˣ) : GaussDiagramB 1 where
  arrows := 1
  circle := fun _ => ↑[tail (0 : Fin 1), head 0]
  sign := fun _ => ε
  nodup := by decide
  mem_iff := by decide

/-- Two arrows of sign `ε` on the circle, the head of each of them next after its tail. -/
abbrev twoArrows (ε : ℤˣ) : GaussDiagramB 1 where
  arrows := 2
  circle := fun _ => ↑[tail (0 : Fin 2), head 0, tail 1, head 1]
  sign := fun _ => ε
  nodup := by decide
  mem_iff := by decide

/-- Two negative arrows on the circle, the tail of each of them next after its head: the diagram
`twoArrows (-1)` with both arrows turned around. -/
abbrev twoArrowsTurned : GaussDiagramB 1 where
  arrows := 2
  circle := fun _ => ↑[head (0 : Fin 2), tail 0, head 1, tail 1]
  sign := fun _ => -1
  nodup := by decide
  mem_iff := by decide

/-! ### Existence, uniqueness and the crossings -/

/-- Every plane knot diagram has a Gauss diagram. -/
theorem exists_hasKnotGaussDiagram (D : PlaneDiagram 1) :
    ∃ G : GaussDiagramB 1, D.HasKnotGaussDiagram G :=
  (exists_hasGaussDiagram D).imp fun G h => (hasKnotGaussDiagram_iff D G).2 h

/-- Two Gauss diagrams of one plane knot diagram differ by a renumbering of the arrows: a
bijection between the arrows that carries the cyclic word of the circle to the cyclic word of the
circle and keeps the signs. -/
theorem HasKnotGaussDiagram.exists_equiv {D : PlaneDiagram 1} {G G' : GaussDiagramB 1}
    (h : D.HasKnotGaussDiagram G) (h' : D.HasKnotGaussDiagram G') :
    ∃ σ : Fin G.arrows ≃ Fin G'.arrows,
      (G.circle 0).map (Prod.map σ id) = G'.circle 0 ∧ ∀ a, G.sign a = G'.sign (σ a) := by
  obtain ⟨σ, hσ, hs⟩ := HasGaussDiagram.exists_equiv ((hasKnotGaussDiagram_iff D G).1 h)
    ((hasKnotGaussDiagram_iff D G').1 h')
  exact ⟨σ, hσ 0, hs⟩

/-- The arrows of the Gauss diagram of a plane knot diagram are the crossings of the diagram, and
the sign of an arrow is the local writhe of its crossing. -/
theorem HasKnotGaussDiagram.exists_bijOn_crossings {D : PlaneDiagram 1} {G : GaussDiagramB 1}
    (h : D.HasKnotGaussDiagram G) :
    ∃ p : Fin G.arrows → EuclideanSpace ℝ (Fin 2),
      Set.BijOn p Set.univ D.crossings ∧ ∀ a, (G.sign a : ℤ) = D.localWrithe (p a) :=
  HasGaussDiagram.exists_bijOn_crossings ((hasKnotGaussDiagram_iff D G).1 h)

/-- The Gauss diagram of a plane knot diagram has one arrow for each crossing, and the sum of the
signs of its arrows is the writhe of the diagram. -/
theorem HasKnotGaussDiagram.arrows_eq_and_writhe_eq {D : PlaneDiagram 1} {G : GaussDiagramB 1}
    (h : D.HasKnotGaussDiagram G) : G.arrows = D.crossingNumber ∧ G.writhe = D.writhe :=
  ⟨HasGaussDiagram.arrows_eq_crossingNumber ((hasKnotGaussDiagram_iff D G).1 h),
    HasGaussDiagram.writhe_eq ((hasKnotGaussDiagram_iff D G).1 h)⟩

/-- The Gauss diagrams of a plane knot diagram without crossings, such as a round circle, are the
Gauss diagrams without arrows. -/
theorem hasKnotGaussDiagram_iff_arrows_eq_zero (D : PlaneDiagram 1) (hD : D.crossings = ∅)
    (G : GaussDiagramB 1) : D.HasKnotGaussDiagram G ↔ G.arrows = 0 :=
  (hasKnotGaussDiagram_iff D G).trans (hasGaussDiagram_iff_arrows_eq_zero D hD G)

/-! ### The figure-eight curve -/

/-- The figure-eight curve `t ↦ (sin t, sin t * cos t)`, its branch at the parameter `0` passing
over its branch at the parameter `π`, is a plane knot diagram with the Gauss diagram of one
positive arrow. -/
theorem exists_hasKnotGaussDiagram_kink :
    ∃ D : PlaneDiagram 1, (∀ t, D 0 t = !₂[Real.sin t, Real.sin t * Real.cos t]) ∧
      (∀ s, D.IsOver 0 s ↔ Real.cos s = 1) ∧ D.HasKnotGaussDiagram (oneArrow 1) := by
  obtain ⟨D, h1, h2, h3⟩ := exists_hasGaussDiagram_kink
  exact ⟨D, h1, h2, (hasKnotGaussDiagram_iff D _).2 h3⟩

/-- The sign of the arrow is the local writhe of the crossing: for the figure-eight diagram, whose
crossing is positive, one arrow of sign `ε` is the Gauss diagram only if `ε = 1`. -/
theorem hasKnotGaussDiagram_kink_iff {D : PlaneDiagram 1}
    (hD : ∀ t, D 0 t = !₂[Real.sin t, Real.sin t * Real.cos t])
    (hover : ∀ s, D.IsOver 0 s ↔ Real.cos s = 1) (ε : ℤˣ) :
    D.HasKnotGaussDiagram (oneArrow ε) ↔ ε = 1 :=
  (hasKnotGaussDiagram_iff D _).trans (hasGaussDiagram_kink_iff hD hover ε)

/-! ### The Lissajous curve -/

/-- The plane curve `t ↦ (sin t, cos 3t)` has two double points, over the parameters `π/6`, `5π/6`
and over `7π/6`, `11π/6`.  With the overcrossings of the knot `t ↦ (sin t, cos 3t, sin 2t)`, the
parameters of double points where `sin 2t` is positive, it is a plane knot diagram with the Gauss
diagram of two negative arrows, the head of each of them next after its tail. -/
theorem exists_hasKnotGaussDiagram_lissajous :
    ∃ D : PlaneDiagram 1, (∀ t, D 0 t = !₂[Real.sin t, Real.cos (3 * t)]) ∧
      (∀ s, D.IsOver 0 s ↔ Real.cos s ^ 2 = 3 / 4 ∧ 0 < Real.sin s * Real.cos s) ∧
        D.HasKnotGaussDiagram (twoArrows (-1)) := by
  obtain ⟨D, h1, h2, h3⟩ := exists_hasGaussDiagram_lissajous
  exact ⟨D, h1, h2, (hasKnotGaussDiagram_iff D _).2 h3⟩

/-- For the Lissajous diagram, whose two crossings are negative, the two arrows with sign `ε`
form the Gauss diagram only if `ε = -1`. -/
theorem hasKnotGaussDiagram_lissajous_iff {D : PlaneDiagram 1}
    (hD : ∀ t, D 0 t = !₂[Real.sin t, Real.cos (3 * t)])
    (hover : ∀ s, D.IsOver 0 s ↔ Real.cos s ^ 2 = 3 / 4 ∧ 0 < Real.sin s * Real.cos s)
    (ε : ℤˣ) : D.HasKnotGaussDiagram (twoArrows ε) ↔ ε = -1 :=
  (hasKnotGaussDiagram_iff D _).trans (hasGaussDiagram_lissajous_iff hD hover ε)

/-- The arrows point from the overcrossing to the undercrossing parameter, and the circle is read
in the direction of the parameter: the Gauss diagram of the Lissajous diagram with both arrows
turned around, which is also that diagram read backwards, is not a Gauss diagram of it. -/
theorem not_hasKnotGaussDiagram_lissajous_turned {D : PlaneDiagram 1}
    (hD : ∀ t, D 0 t = !₂[Real.sin t, Real.cos (3 * t)])
    (hover : ∀ s, D.IsOver 0 s ↔ Real.cos s ^ 2 = 3 / 4 ∧ 0 < Real.sin s * Real.cos s) :
    ¬ D.HasKnotGaussDiagram twoArrowsTurned := fun h =>
  not_hasGaussDiagram_lissajous_turned hD hover ((hasKnotGaussDiagram_iff D _).1 h)

/-- Every crossing has exactly one arrow: every Gauss diagram of the Lissajous diagram, which has
two crossings, has two arrows. -/
theorem HasKnotGaussDiagram.arrows_lissajous {D : PlaneDiagram 1}
    (hD : ∀ t, D 0 t = !₂[Real.sin t, Real.cos (3 * t)])
    (hover : ∀ s, D.IsOver 0 s ↔ Real.cos s ^ 2 = 3 / 4 ∧ 0 < Real.sin s * Real.cos s)
    {G : GaussDiagramB 1} (h : D.HasKnotGaussDiagram G) : G.arrows = 2 :=
  HasGaussDiagram.arrows_lissajous hD hover ((hasKnotGaussDiagram_iff D G).1 h)

/-! ### Mirror image and reverse -/

/-- The Gauss diagram of the mirror image of a plane knot diagram is the Gauss diagram with every
arrow turned around and every sign changed. -/
theorem HasKnotGaussDiagram.mirror {D : PlaneDiagram 1} {G : GaussDiagramB 1}
    (h : D.HasKnotGaussDiagram G) : D.mirror.HasKnotGaussDiagram G.mirror :=
  (hasKnotGaussDiagram_iff _ _).2 (HasGaussDiagram.mirror ((hasKnotGaussDiagram_iff D G).1 h))

/-- The Gauss diagram of the reverse of a plane knot diagram is the Gauss diagram with the circle
read backwards, the arrows and their signs being kept. -/
theorem HasKnotGaussDiagram.reverse {D : PlaneDiagram 1} {G : GaussDiagramB 1}
    (h : D.HasKnotGaussDiagram G) : D.reverse.HasKnotGaussDiagram G.reverse :=
  (hasKnotGaussDiagram_iff _ _).2 (HasGaussDiagram.reverse ((hasKnotGaussDiagram_iff D G).1 h))

end Diagram.KnotGaussDiagramSanity
