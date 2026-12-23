/-
Tests for rings of bigons.
-/
import Canon.Diagram.Alternating
import Canon.Diagram.Reduced
import Canon.Lemmas.Diagram.Checkerboard
import Canon.Lemmas.Homfly.Examples
import Canon.Lemmas.Knot.Menasco.NecklaceCode
import Canon.Published3.LinkDiagram.BigonRing

/-!
# Tests for rings of bigons

* The standard diagrams of the Hopf link and of the trefoil are rings of bigons, and that of the
  figure eight knot is not.  Neither are circles without crossings, also next to a Hopf link.
* A ring of bigons that is alternating is the diagram of a closed braid with two
  strands and equal crossings, the standard diagram of a `(2, q)` torus link.
-/

namespace Published3.LinkDiagram.BigonRingSanity

open Diagram LinkPoly

variable {D : PD}

/-- In a connected alternating diagram the black corners are those at which one leaves on strands of
one kind, either always over or always under. -/
theorem exists_eq_isOver (hc : D.IsConnected) (ha : D.IsAlternating) {χ : D.Dart → Bool}
    (hχ : D.IsCheckerboardColouring χ) : ∃ o, ∀ d, χ d = true ↔ D.isOver d = o := by
  rcases hc with ⟨h0, -⟩ | ⟨-, hc⟩
  · exact ⟨true, fun d => absurd d.1.isLt (by omega)⟩
  let ψ : D.Dart → Bool := fun d => χ d == D.isOver d
  have h1 : ∀ d, ψ (D.edge d) = ψ d := fun d => by
    show (χ (D.edge d) == D.isOver (D.edge d)) = (χ d == D.isOver d)
    rw [hχ.2, ha]
    cases χ d <;> cases D.isOver d <;> rfl
  have h2 : ∀ c i, ψ (c, i) = ψ (c, 0) := fun c => by
    refine (by decide : ∀ f : ZMod 4 → Bool, (∀ i, f (i + 1) = f i) → ∀ i, f i = f 0) _ fun i => ?_
    show (χ (c, i + 1) == D.isOver (c, i + 1)) = (χ (c, i) == D.isOver (c, i))
    have h : χ (c, i + 1) = !χ (c, i) := D.checkerboard_rot hχ.1 hχ.2 (c, i)
    rw [h, D.isOver_rot]
    cases χ (c, i) <;> cases D.isOver (c, i) <;> rfl
  have h5 : ∀ c i, ψ ((D.edge (c, i)).1, 0) = ψ (c, 0) := fun c i =>
    (h2 _ (D.edge (c, i)).2).symm.trans ((h1 (c, i)).trans (h2 c i))
  obtain ⟨c₀⟩ := hc.nonempty
  have h3 : ∀ c, ψ (c, 0) = ψ (c₀, 0) := fun c => by
    have h := (SimpleGraph.reachable_iff_reflTransGen c₀ c).1 (hc.preconnected c₀ c)
    induction h with
    | refl => rfl
    | tail _ hr ih =>
      rename_i x y _
      rw [← ih]
      rcases hr.2 with ⟨i, hi⟩ | ⟨i, hi⟩
      · rw [← hi, h5]
      · rw [← hi, h5]
  refine ⟨ψ (c₀, 0), fun d => ?_⟩
  have h4 : ψ d = ψ (c₀, 0) := (h2 d.1 d.2).trans (h3 d.1)
  rw [← h4]
  show _ ↔ _ = (χ d == D.isOver d)
  cases χ d <;> cases D.isOver d <;> decide

/-- A connected alternating diagram is a ring of bigons exactly when this can be seen at the ends of
one kind. -/
theorem isBigonRing_iff (hc : D.IsConnected) (h0 : 0 < D.numCrossings) (ha : D.IsAlternating) :
    IsBigonRing D ↔
      ∃ o, ∀ d, D.isOver d = o → D.nextCorner d ≠ d ∧ D.nextCorner (D.nextCorner d) = d := by
  constructor
  · rintro ⟨-, -, χ, hχ, h⟩
    obtain ⟨o, ho⟩ := exists_eq_isOver hc ha hχ
    exact ⟨o, fun d hd => h d ((ho d).2 hd)⟩
  · rintro ⟨o, h⟩
    refine ⟨hc, h0, fun d => D.isOver d == o, ⟨fun d => ?_, fun d => ?_⟩,
      fun d hd => h d (by simpa using hd)⟩
    · show (D.isOver (D.rot (D.edge d)) == o) = _
      rw [PD.isOver_rot_eq_not, ha, Bool.not_not]
    · show (D.isOver (D.edge d) == o) = !(D.isOver d == o)
      rw [ha]
      cases D.isOver d <;> cases o <;> rfl

/-- The standard diagrams of the Hopf link and of the trefoil are rings of bigons. -/
theorem isBigonRing_trefoil :
    IsBigonRing HomflyExample.hopf ∧ IsBigonRing HomflyExample.trefoilLeft :=
  ⟨(isBigonRing_iff (by decide) (by decide) (by decide)).2 (by decide),
    (isBigonRing_iff (by decide) (by decide) (by decide)).2 (by decide)⟩

/-- The standard diagram of the figure eight knot is not a ring of bigons. -/
theorem not_isBigonRing_figureEight : ¬ IsBigonRing HomflyExample.figureEight := by
  rw [isBigonRing_iff (by decide +kernel) (by decide) (by decide +kernel)]
  decide +kernel

/-- Circles without crossings are not a ring of bigons. -/
theorem not_isBigonRing_loops (k : ℕ) : ¬ IsBigonRing (HomflyExample.loops k) := fun h =>
  absurd h.2.1 (lt_irrefl 0)

/-- The standard diagram of the Hopf link next to a circle is not a ring of bigons. -/
theorem not_isBigonRing_hopf_circle : ¬ IsBigonRing { HomflyExample.hopf with loops := 1 } :=
  fun h => absurd h.1 (by decide)

/-- An alternating ring of bigons, no arc of which is a small loop, is the diagram of a
closed braid with two strands all of whose crossings are equal. -/
theorem exists_iso_closureDiagram (ha : D.IsAlternating) (hk : ∀ d, D.edge d ≠ D.rot d)
    (h : IsBigonRing D) :
    ∃ o, (Braid.closureDiagram (n := 2)
      (List.replicate D.numCrossings ((0 : Fin (2 - 1)), o))).Iso D := by
  obtain ⟨hc, h0, -⟩ := id h
  obtain ⟨o, h⟩ := (isBigonRing_iff hc h0 ha).1 h
  refine ⟨!o, Knot.Menasco.iso_closureDiagram_of_bigon hc ha hk (fun d hd => ?_) ⟨0, h0⟩⟩
  have h1 := (h (D.edge d) (by rw [ha, hd, Bool.not_not])).2
  rw [PD.nextCorner_edge] at h1
  rw [← h1]
  exact Prod.ext rfl (add_sub_cancel_right _ _).symm

end Published3.LinkDiagram.BigonRingSanity
