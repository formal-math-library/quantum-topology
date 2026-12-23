/-
Reidemeister's theorem for plane diagrams of tangles: proof.
-/
import Canon.Tangle.Diagram.Statements
import Canon.Lemmas.Tangle.IsotopyChain
import Canon.Lemmas.Tangle.ChainIsotopy

/-!
# Reidemeister's theorem for plane diagrams of tangles: proof

An isotopy between two `(m, n)`-tangles in generic position, in one box, is first made vertical
near the two faces of the box and then put in general position: the projections of its members
are generic except at finitely many times, at each of which exactly one nondegenerate cusp,
tangency or triple point occurs.  Between exceptional times the diagrams are isotopic, and an
exceptional time is passed by one Reidemeister move followed by an isotopy of diagrams; this is
`TangleB.eqvGen_of_fixedEndIsotopic`.  Conversely every isotopy of diagrams and every move is
realised by an isotopy of tangles with fixed end points.
-/

open Set

namespace TangleB

/-- **Reidemeister's theorem for plane diagrams of tangles** (Khovanov, Proposition 10); proved. Two
`(m, n)`-tangles in generic position are isotopic as unoriented tangles if and only if their
plane diagrams are connected by a chain of isotopies of plane diagrams, insertions and removals
of curls of either twist, tangency moves and triple point moves.

Route: the source states the proposition without proof; the proof here is the general position
argument for smooth isotopies. From an isotopy to a chain, in one box
(`TangleB.eqvGen_of_fixedEndIsotopic`): the isotopy is made vertical near the faces
(`TangleB.exists_isCollared_family`) and generic (`TangleB.exists_generic_family`: finitely many
exceptional times, one nondegenerate cusp, tangency or triple point at each); between exceptional
times the diagrams are isotopic and the times are passed one by one
(`TangleB.reflTransGen_of_events`, `TangleB.exists_chain_through_event`), each through a hybrid
tangle (`TangleB.eventually_exists_isHybrid`) by a first, second or third move
(`TangleB.IsCuspEvent.exists_isCurlMove`, `TangleB.IsTangencyEvent.exists_isTangencyMove`,
`TangleB.IsTripleEvent.exists_isTriplePointMove`), and `TangleB.eqvGen_of_reflTransGen` reads the
chain as the generated equivalence. Tangles with one image have equally many closed components
(`TangleB.eq_of_carrier_eq`), and general position and the standard ends depend only on the image
(`TangleB.exists_width_eq_of_carrier_eq`, `TangleB.hasGenericProjection_of_carrier_eq`,
`TangleB.isEvenTangle_of_carrier_eq`). From a chain to an isotopy: every step is realised by an
isotopy with fixed end points up to the image (`TangleB.exists_fixedEndIsotopic_of_step`), and the
steps are composed by `TangleB.exists_fixedEndIsotopic_of_eqvGen`. Departures: none from the
statement; the source gives no proof to depart from. -/
theorem isotopic_iff_chain_of_moves_proved (m n : ℕ) {c c' : ℕ} (T : TangleB (n + m) c)
    (T' : TangleB (n + m) c') (hT : T.IsEvenTangle m n) (hT' : T'.IsEvenTangle m n)
    (hg : T.HasGenericProjection) (hg' : T'.HasGenericProjection) :
    (∃ T₁ T₂ : TangleB (n + m) c, (T₁.IsEvenTangle m n ∧ T₁.carrier = T.carrier) ∧
        (T₂.IsEvenTangle m n ∧ T₂.carrier = T'.carrier) ∧ T₁.FixedEndIsotopic T₂) ↔
      ∃ T₁ T₂ : TangleB (n + m) c, (T₁.IsEvenTangle m n ∧ T₁.carrier = T.carrier) ∧
        (T₂.IsEvenTangle m n ∧ T₂.carrier = T'.carrier) ∧
        Relation.EqvGen
          (fun D D' : TangleB (n + m) c =>
            (D.IsEvenTangle m n ∧ D.HasGenericProjection) ∧
            (D'.IsEvenTangle m n ∧ D'.HasGenericProjection) ∧
            (D.DiagramIsotopic D' ∨ D.IsCurlMove false D' ∨ D.IsCurlMove true D' ∨
              D.IsTangencyMove D' ∨ D.IsTriplePointMove D'))
          T₁ T₂ := by
  constructor
  · -- an isotopy in a common box gives a chain of diagrams in that box
    rintro ⟨T₁, T₂, ⟨he₁, hc₁⟩, ⟨he₂, hc₂⟩, hiso⟩
    obtain rfl : c = c' := eq_of_carrier_eq hc₂
    -- general position depends only on the image
    have hg₁ : T₁.HasGenericProjection := by
      obtain ⟨T₃, hw₃, hh₃, hc₃, -, hg₃⟩ :=
        exists_width_eq_of_carrier_eq (m := m) (n := n) (hT.1.trans he₁.1.symm) hc₁.symm
      exact hasGenericProjection_of_carrier_eq hw₃ (hh₃.trans (hT.1.trans he₁.1.symm))
        (hc₃.trans hc₁.symm) (hg₃ hg)
    have hg₂ : T₂.HasGenericProjection := by
      obtain ⟨T₃, hw₃, hh₃, hc₃, -, hg₃⟩ :=
        exists_width_eq_of_carrier_eq (m := m) (n := n) (hT'.1.trans he₂.1.symm) hc₂.symm
      exact hasGenericProjection_of_carrier_eq hw₃ (hh₃.trans (hT'.1.trans he₂.1.symm))
        (hc₃.trans hc₂.symm) (hg₃ hg')
    exact ⟨T₁, T₂, ⟨he₁, hc₁⟩, ⟨he₂, hc₂⟩, eqvGen_of_fixedEndIsotopic he₁ he₂ hg₁ hg₂ hiso⟩
  · -- a chain of diagrams is realised by an isotopy: step by step
    rintro ⟨T₁, T₂, ⟨he₁, hc₁⟩, ⟨he₂, hc₂⟩, hchain⟩
    obtain ⟨hw, hh, T₃, hc₃, hiso⟩ := exists_fixedEndIsotopic_of_eqvGen
      (fun D D' h => exists_fixedEndIsotopic_of_step h.2.2) hchain
    exact ⟨T₁, T₃, ⟨he₁, hc₁⟩, ⟨isEvenTangle_of_carrier_eq (hw.symm.trans hiso.width_eq)
      (hh.symm.trans hiso.height_eq) hc₃.symm he₂, hc₃.trans hc₂⟩, hiso⟩

end TangleB
