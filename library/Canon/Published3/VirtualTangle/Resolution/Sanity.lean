/-
Tests for the resolutions of a virtual tangle diagram.
-/
import Canon.Published3.VirtualTangle.Resolution
import Canon.Published3.VirtualTangle.Diagram.Sanity
import Canon.Lemmas.BarNatan.PlanarCrossingless
import Canon.Lemmas.BarNatan.PlanarRelabel

/-!
# Tests for the resolutions of a virtual tangle diagram

* Examples: the two resolutions of the crossing, the virtual crossing, whose two arcs pass each
  other, and the virtual Hopf link, whose two resolutions are one closed curve each.
* For a tangle diagram in the disk the resolution is its smoothing, and the matching is
  crossingless.
* The matching has no fixed points and is its own inverse.
* Two records of one diagram have the same resolutions, at corresponding states.
-/

namespace Published3.VirtualTangleDiagram.Sanity

open BarNatan BarNatan.TangleDiagram

variable {k : ℕ}

/-! ### Examples -/

/-- When the strand from the end `1` to the end `3` is over, the `0`-smoothing of the crossing joins
`1` to `0` and `3` to `2`, and the `1`-smoothing joins `1` to `2` and `3` to `0`.  For the opposite
crossing they are exchanged. -/
theorem stateMatching_crossing : ∀ (o b : Bool) (q : Fin 4),
    stateMatching (crossing o) (fun _ => b) q =
      if o = b then ![3, 2, 1, 0] q else ![1, 0, 3, 2] q := by
  decide +kernel

/-- The arcs of a resolution may pass each other, as those of the virtual crossing. -/
theorem stateMatching_virtualCrossing (s) :
    ∀ q, stateMatching virtualCrossing s q = ![2, 3, 0, 1] q := by
  decide +kernel +revert

/-- Both resolutions of the virtual Hopf link are one closed curve. -/
theorem loops_resolution_virtualHopfLink (s) : (resolution virtualHopfLink s).loops = 1 := by
  decide +kernel +revert

/-! ### Diagrams in the disk -/

/-- The closed curves of a resolution are the loops of the composed smoothing. -/
theorem loops_resolution (D : VirtualTangleDiagram k) (s : Fin D.numCrossings → Bool) :
    (resolution D s).loops =
      Fintype.card (D.arcs.smoothing fun c => crossingSmoothing (D.oddOver c) (s c)).Loop := by
  refine Eq.trans ?_ (Fintype.card_congr (Equiv.refl
    (D.arcs.SmoothingLoop fun c => crossingSmoothing (D.oddOver c) (s c))))
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma]
  exact add_assoc _ _ _

/-- For a tangle diagram in the disk the resolution is the smoothing of the diagram: it joins the
ends in the same way and has as many closed curves. -/
theorem stateMatching_ofPlanar (T : TangleDiagram k) (s : T.State) :
    (∀ q, stateMatching (ofPlanar T) s q = (T.smoothing s).pair q) ∧
      (resolution (ofPlanar T) s).loops = Fintype.card (T.smoothing s).Loop := by
  have h : T.arcs.IsDrawable := (exists_ofPlanar_eq_iff (ofPlanar T)).1 ⟨T, rfl⟩
  exact ⟨fun q => (h.smoothing_pair _ q).symm, loops_resolution (ofPlanar T) s⟩

/-- The arcs of the resolutions of a diagram that can be drawn in the disk do not cross. -/
theorem stateMatching_crossingless (D : VirtualTangleDiagram k) (h : D.arcs.IsDrawable)
    (s : Fin D.numCrossings → Bool) (p q : Fin k) (h1 : p < q) (h2 : q < stateMatching D s p) :
    stateMatching D s q < stateMatching D s p := by
  obtain ⟨T, rfl⟩ := (exists_ofPlanar_eq_iff D).2 h
  rw [(stateMatching_ofPlanar T s).1] at h2 ⊢
  rw [(stateMatching_ofPlanar T s).1]
  exact (T.smoothing s).noncrossing p q h1 h2

/-! ### The matching -/

/-- Every end is joined to another end, which is joined to it. -/
theorem stateMatching_stateMatching (D : VirtualTangleDiagram k) (s : Fin D.numCrossings → Bool)
    (q : Fin k) : stateMatching D s (stateMatching D s q) = q ∧ stateMatching D s q ≠ q :=
  ⟨D.arcs.smoothingPair_smoothingPair _ q, D.arcs.smoothingPair_ne _ q⟩

/-- Two records of one diagram have the same resolutions at corresponding states. -/
theorem exists_stateMatching_eq_of_isIso {D D' : VirtualTangleDiagram k} (h : IsIso D D') :
    ∃ e : Fin D.numCrossings ≃ Fin D'.numCrossings, ∀ s : Fin D'.numCrossings → Bool,
      (∀ q, stateMatching D' s q = stateMatching D (s ∘ e) q) ∧
        (resolution D' s).loops = (resolution D (s ∘ e)).loops := by
  obtain ⟨hl, e, r, hp, ho⟩ := h
  refine ⟨e, fun s => ?_⟩
  have a := fun c =>
    crossingRot (D.oddOver c) (s (e c)) (r c) (D'.oddOver (e c)) (s (e c)) (ho c) rfl
  refine ⟨smoothingPair_relabel (O' := fun c => crossingSmoothing (D'.oddOver c) (s c)) hp a, ?_⟩
  rw [loops_resolution, loops_resolution]
  exact (Fintype.card_congr (relabelIso (O' := fun c => crossingSmoothing (D'.oddOver c) (s c)) hp
    (finCongr hl) a).loop).symm

end Published3.VirtualTangleDiagram.Sanity
