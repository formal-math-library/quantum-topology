import Canon.Topology.Knot.FiniteType.ChordDiagram.Skeleton


noncomputable section

open Set unitInterval

namespace UniTrivalentGraph

variable {X : TangleSkeleton}

theorem IsChordDiagram.of_rel {D D' : UniTrivalentGraph X.Point} (e : D.HalfEdge ≃ D'.HalfEdge)
    (φ : X.Reparam) (H : ∀ h, D'.pair (e h) = e (D.pair h) ∧ D'.rot (e h) = e (D.rot h) ∧
      D'.foot (e h) = (D.foot h).map φ.toFun) :
    D.IsChordDiagram X ↔ D'.IsChordDiagram X := by
  have hend : ∀ (j : Fin X.arcs) (b : I), φ.arc j b = b → ∀ p : X.Point,
      (φ.toFun p = .inr (j, b) ↔ p = .inr (j, b)) := by
    intro j b hb p
    rcases p with ⟨i, z⟩ | ⟨j', s⟩
    · show Sum.inl _ = _ ↔ _
      exact ⟨fun h => absurd h Sum.inl_ne_inr, fun h => absurd h Sum.inl_ne_inr⟩
    · have hmem : φ.arc j' s ∈ Icc (0 : ℝ) 1 :=
        ⟨φ.arc_zero j' ▸ (φ.arc_strictMono j').monotone s.2.1,
          φ.arc_one j' ▸ (φ.arc_strictMono j').monotone s.2.2⟩
      show Sum.inr (j', projIcc 0 1 zero_le_one (φ.arc j' s)) = _ ↔ _
      rw [projIcc_of_mem _ hmem, Sum.inr.injEq, Sum.inr.injEq, Prod.mk.injEq, Prod.mk.injEq]
      refine and_congr_right fun hj => ?_
      subst hj
      rw [Subtype.ext_iff, Subtype.ext_iff]
      constructor
      · intro h
        exact (φ.arc_strictMono j').injective (h.trans hb.symm)
      · intro h
        show φ.arc j' s = b
        rw [h, hb]
  have hfoot : ∀ h (q : X.Point), (∀ p, φ.toFun p = q ↔ p = q) →
      (D'.foot (e h) = some q ↔ D.foot h = some q) := by
    intro h q hq
    rw [(H h).2.2, Option.map_eq_some_iff]
    constructor
    · rintro ⟨a, ha, hφ⟩
      rw [ha, (hq a).1 hφ]
    · intro ha
      exact ⟨q, ha, (hq q).2 rfl⟩
  have hnone : ∀ h, D'.foot (e h) = none ↔ D.foot h = none := by
    intro h
    rw [(H h).2.2, Option.map_eq_none_iff]
  have hrot : ∀ h, D'.rot (e h) = e h ↔ D.rot h = h := by
    intro h
    rw [(H h).2.1, e.apply_eq_iff_eq]
  have h0 : ∀ j, ∀ p, φ.toFun p = .inr (j, 0) ↔ p = .inr (j, 0) := fun j =>
    hend j 0 (φ.arc_zero j)
  have h1 : ∀ j, ∀ p, φ.toFun p = .inr (j, 1) ↔ p = .inr (j, 1) := fun j =>
    hend j 1 (φ.arc_one j)
  constructor
  · rintro ⟨⟨hs, he⟩, hr⟩
    refine ⟨⟨fun h' hh => ?_, fun h' j => ?_⟩, fun h' => ?_⟩
    · obtain ⟨h, rfl⟩ := e.surjective h'
      rw [Ne, hnone]
      exact hs h ((hrot h).1 hh)
    · obtain ⟨h, rfl⟩ := e.surjective h'
      rw [Ne, Ne, hfoot h _ (h0 j), hfoot h _ (h1 j)]
      exact he h j
    · obtain ⟨h, rfl⟩ := e.surjective h'
      exact (hrot h).2 (hr h)
  · rintro ⟨⟨hs, he⟩, hr⟩
    refine ⟨⟨fun h hh => ?_, fun h j => ?_⟩, fun h => ?_⟩
    · rw [Ne, ← hnone]
      exact hs (e h) ((hrot h).2 hh)
    · rw [Ne, Ne, ← hfoot h _ (h0 j), ← hfoot h _ (h1 j)]
      exact he (e h) j
    · exact (hrot h).1 (hr (e h))

end UniTrivalentGraph
