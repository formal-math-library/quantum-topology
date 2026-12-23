import Canon.Other.Proofs.LinkHomology.BarNatan.Cobordism
import Canon.Other.Proofs.Lemmas.Knot.Tangle.Planarity

/-!
# The smoothing of a planar tangle code at a state

A state of a tangle diagram resolves each crossing by its `0`- or `1`-smoothing. What is left is a
smoothing of the disc: the closed circles and the planar matching of the boundary points by arcs.
The pieces swept out between two states are recorded as components of a surface.
-/

namespace Canon.UnorientedVirtualTangleDiagram

open Sum BarNatan

variable {b : ℕ} (D : UnorientedVirtualTangleDiagram b)

/-- The closed circles of a state that pass through crossings, as sets of places. -/
abbrev circleSet (B : Finset (Fin D.numCrossings)) : Finset (Finset D.Place) :=
  (Finset.univ.image (closureUnder D.edge (D.smoothPartner B))).filter
    fun S => ∀ i, Sum.inr i ∉ S

variable {D}

/-- The arcs of a state of a planar code, as a planar matching of the boundary points. -/
def stateMatching (hD : D.IsPlanar) (B : Finset (Fin D.numCrossings)) : PlanarMatching 0 b where
  partner := Sum.elim Fin.elim0 fun i => inr (D.stateOtherEnd B i)
  partner_involutive := by
    rintro (i | i)
    · exact i.elim0
    · simp [D.stateOtherEnd_stateOtherEnd]
  partner_ne := by
    rintro (i | i)
    · exact i.elim0
    · simp [D.stateOtherEnd_ne]
  noncrossing := by
    rintro (i | i) (j | j)
    iterate 2 exact i.elim0
    · exact j.elim0
    simp only [PlanarMatching.boundaryPosition_inr, Sum.elim_inr]
    rintro ⟨h₁, h₂, h₃⟩
    refine hD.stateOtherEnd_noncrossing B (D.stateOtherEnd B j) (D.stateOtherEnd B i) ?_ ?_ ?_
    all_goals simp only [D.stateOtherEnd_stateOtherEnd, Fin.lt_def]; omega

/-- The smoothing of a planar tangle code at a state, the set `B` of crossings with the
`1`-smoothing: its closed circles, free circles included, and its arcs.


-/
def stateSmoothing (hD : D.IsPlanar) (B : Finset (Fin D.numCrossings)) : Smoothing b where
  Circle := {S // S ∈ D.circleSet B} ⊕ Fin D.numFreeCircles
  matching := stateMatching hD B

variable (D)

/-- The partition of the places by what is connected in the union of two states. -/
abbrev sweepSetoid (B B' : Finset (Fin D.numCrossings)) : Setoid D.Place :=
  D.stateSetoid B ⊔ D.stateSetoid B'

open scoped Classical in
/-- The piece of the union of two states that a set of places lies on. -/
noncomputable def sweepClass (B B' : Finset (Fin D.numCrossings)) (K : Finset D.Place) :
    Finset D.Place :=
  {y | ∃ x ∈ K, D.sweepSetoid B B' x y}

variable {D}

/-- The piece between two states on which an atom of their boundary lies. -/
noncomputable def atomPiece (hD : D.IsPlanar) (B B' : Finset (Fin D.numCrossings)) :
    Atom (stateSmoothing hD B) (stateSmoothing hD B') →
      Finset D.Place ⊕ Fin D.numFreeCircles :=
  Sum.elim (Sum.map (fun K => D.sweepClass B B' K.1) id)
    (Sum.elim (Sum.map (fun K => D.sweepClass B B' K.1) id)
      fun i => inl (D.sweepClass B B' {inr i}))

/-- The surface between two states: one component for each piece of their union, of degree minus
the number of changed crossings on it, and a cylinder on each free circle. -/
noncomputable def sweepComponents (hD : D.IsPlanar) (B B' : Finset (Fin D.numCrossings)) :
    Multiset (ComponentData (Atom (stateSmoothing hD B) (stateSmoothing hD B'))) :=
  (Finset.univ.image (atomPiece hD B B')).val.map fun P =>
    { boundary := {a | atomPiece hD B B' a = P}
      degree := Sum.elim (fun C => -(({c ∈ B' \ B | inl (c, 0) ∈ C}).card : ℤ)) (fun _ => 0) P
      dots := 0 }

theorem countP_sweepComponents (hD : D.IsPlanar) (B B' : Finset (Fin D.numCrossings))
    (a : Atom (stateSmoothing hD B) (stateSmoothing hD B')) :
    (sweepComponents hD B B').countP (fun p => a ∈ p.boundary) = 1 := by
  rw [sweepComponents, Multiset.countP_map, ← Finset.filter_val, ← Finset.card_def,
    Finset.card_eq_one]
  refine ⟨atomPiece hD B B' a, ?_⟩
  ext P
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨fun h => h.2.symm, fun h => ⟨⟨a, h.symm⟩, h.symm⟩⟩

end Canon.UnorientedVirtualTangleDiagram
