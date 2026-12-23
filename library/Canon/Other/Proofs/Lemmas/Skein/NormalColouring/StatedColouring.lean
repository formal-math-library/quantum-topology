import Canon.Other.Proofs.Lemmas.Skein.NormalColouring.CornerData
import Canon.Other.Proofs.Lemmas.Skein.Triangulation.CornerCycle
import Mathlib.Data.Fintype.Card

/-!
# Normal stated colourings and their exponents

A simple diagram in normal position is recorded by the numbers of its segments at the corners.
The arcs parallel to a corner arc at a puncture on the boundary run through all corners of its
fan, so a diagram of Müller's basis is given by non-negative corner numbers with a zero in every
such fan, and an integer at each of these fans: the number of parallel corner arcs times their
sign. Its exponent is the sum of the corner numbers and the fan integers along each side.

A colouring is determined by its exponent.

## Main results

* `Canon.TriangleGluing.StatedColouring.exponent_injective`
-/

noncomputable section

namespace Canon.TriangleGluing

variable {E F : Type*} (G : TriangleGluing E F)

/-- The classes of corners about the punctures. -/
abbrev Fan : Type _ := Quot G.NextCorner

/-- An integer constant on each fan is a corner datum. -/
theorem isCornerData_comp_fan [Finite F] (k : G.Fan → ℤ) :
    G.IsCornerData fun c => k (Quot.mk _ c) := fun h h' e => by
  rcases eq_or_ne h h' with rfl | hne
  · rfl
  have key : ∀ a b : F × Fin 3, G.side a.1 a.2 = G.side b.1 b.2 → a ≠ b →
      (Quot.mk _ a : G.Fan) = Quot.mk _ (prevSide b) := fun a b he hab => Quot.sound <| by
    have hb : ((prevSide b).1, (prevSide b).2 + 1) = b := nextSide_prevSide b
    refine ⟨?_, fun h => hab.symm (hb.symm.trans h)⟩
    rw [show G.side (prevSide b).1 ((prevSide b).2 + 1) = G.side b.1 b.2 from
      congrArg (fun p : F × Fin 3 => G.side p.1 p.2) hb, he]
  simp only [key h h' e hne, key h' h e.symm hne.symm]
  ring

variable {G}

/-- Next corners both lie on cycles or both do not. -/
theorem cycle_iff_of_nextCorner [Finite F] {c d : F × Fin 3} (h : G.NextCorner c d) :
    Relation.TransGen G.NextCorner c c ↔ Relation.TransGen G.NextCorner d d := by
  refine ⟨fun hc => ?_, fun hd => ?_⟩
  · exact Relation.TransGen.tail' (G.reflTransGen_of_reflTransGen_cycle hc (.single h)) h
  · obtain ⟨z, hdz, hzd⟩ := Relation.TransGen.tail'_iff.1 hd
    exact Relation.TransGen.head' h (G.nextCorner_leftUnique hzd h ▸ hdz)

/-- The corners of one fan all lie on cycles or none does. -/
theorem cycle_iff_of_fan_eq [Finite F] {c d : F × Fin 3}
    (h : (Quot.mk _ c : G.Fan) = Quot.mk _ d) :
    Relation.TransGen G.NextCorner c c ↔ Relation.TransGen G.NextCorner d d := by
  have key : ∀ a b, Relation.EqvGen G.NextCorner a b →
      (Relation.TransGen G.NextCorner a a ↔ Relation.TransGen G.NextCorner b b) := fun a b e => by
    induction e with
    | rel a b hab => exact cycle_iff_of_nextCorner hab
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih ih' => exact ih.trans ih'
  exact key c d (Quot.eqvGen_exact h)

variable (G)

/-- A normal stated colouring: the numbers of segments at the corners of the arcs parallel to no
corner arc, and the signed numbers of corner arcs at the fans of the punctures on the boundary. -/
structure StatedColouring where
  /-- The segments at each corner, corner arcs left out. -/
  arcs : F × Fin 3 → ℕ
  /-- The segments match across the edges. -/
  isCornerData : G.IsCornerData fun c => (arcs c : ℤ)
  /-- Round a puncture on the boundary some corner has no segment. -/
  exists_arcs_eq_zero : ∀ c, ¬Relation.TransGen G.NextCorner c c →
    ∃ c', (Quot.mk _ c' : G.Fan) = Quot.mk _ c ∧ arcs c' = 0
  /-- The parallel corner arcs at each fan, counted with their sign. -/
  twist : G.Fan → ℤ
  /-- There are no corner arcs at interior punctures. -/
  twist_eq_zero : ∀ c, Relation.TransGen G.NextCorner c c → twist (Quot.mk _ c) = 0

namespace StatedColouring

variable {G}

/-- The exponent of a colouring. -/
def exponent (C : G.StatedColouring) : E → ℤ :=
  G.edgeSum fun c => (C.arcs c : ℤ) + C.twist (Quot.mk _ c)

variable [Finite F]

/-- The segments with the corner arcs form a corner datum. -/
theorem isCornerData_add_twist (C : G.StatedColouring) :
    G.IsCornerData fun c => (C.arcs c : ℤ) + C.twist (Quot.mk _ c) :=
  C.isCornerData.add (G.isCornerData_comp_fan C.twist)

/-- The exponent on the edge of a side. -/
theorem exponent_side (C : G.StatedColouring) (h : F × Fin 3) :
    C.exponent (G.side h.1 h.2) = (C.arcs h : ℤ) + C.twist (Quot.mk _ h) +
      ((C.arcs (prevSide h) : ℤ) + C.twist (Quot.mk _ (prevSide h))) :=
  edgeSum_side C.isCornerData_add_twist h

/-- The corner coordinates of the exponent. -/
theorem corner_exponent (C : G.StatedColouring) (c : F × Fin 3) :
    G.corner C.exponent c = (C.arcs c : ℤ) + C.twist (Quot.mk _ c) :=
  corner_edgeSum C.isCornerData_add_twist c

/-- A colouring is determined by its exponent. -/
theorem exponent_injective : Function.Injective (exponent (G := G)) := fun C C' h => by
  have hsum : ∀ c, (C.arcs c : ℤ) + C.twist (Quot.mk _ c) =
      (C'.arcs c : ℤ) + C'.twist (Quot.mk _ c) := fun c => by
    rw [← corner_exponent, ← corner_exponent, h]
  have htwist : C.twist = C'.twist := funext fun p => Quot.inductionOn p fun c => by
    by_cases hc : Relation.TransGen G.NextCorner c c
    · rw [C.twist_eq_zero c hc, C'.twist_eq_zero c hc]
    obtain ⟨a, ha, ha0⟩ := C.exists_arcs_eq_zero c hc
    obtain ⟨b, hb, hb0⟩ := C'.exists_arcs_eq_zero c hc
    have h₁ := hsum a
    have h₂ := hsum b
    rw [ha, ha0] at h₁
    rw [hb, hb0] at h₂
    omega
  have harcs : C.arcs = C'.arcs := funext fun c => by
    have := hsum c
    rw [htwist] at this
    omega
  cases C
  cases C'
  cases htwist
  cases harcs
  rfl

end StatedColouring

end Canon.TriangleGluing
