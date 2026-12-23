import Canon.Other.Proofs.Lemmas.Manifold.PolygonGluing
import Canon.Other.Proofs.QuantumInvariant.TuraevViro.SurfaceStateSpace

/-!
# The sides of a polygon of a surface with marked discs

Whatever side the list begins with, it lists every side of the polygon once.
-/

namespace Canon.TuraevViro

variable {G : PolygonGluing} {δ : Type} (D : DiscMarking G δ)

/-- A side is listed for exactly the polygon it belongs to. -/
theorem DiscMarking.mem_sides_iff (p : G.Face) (d : G.Edge × Bool) :
    d ∈ D.sides p ↔ (G.side.symm d).1 = p := by
  obtain ⟨i, hi⟩ := D.exists_firstSide p
  obtain ⟨⟨q, a⟩, rfl⟩ := G.side.surjective d
  simp only [DiscMarking.sides, hi, List.mem_map, List.mem_range, PolygonGluing.next_iterate_side,
    EmbeddingLike.apply_eq_iff_eq, Equiv.symm_apply_apply]
  constructor
  · rintro ⟨j, -, h⟩
    exact (congrArg Sigma.fst h).symm
  · rintro rfl
    refine ⟨(a + G.numSides q - i : ℕ) % G.numSides q, Nat.mod_lt _ (G.numSides_pos q), ?_⟩
    congr 1
    refine Fin.ext ?_
    rw [PolygonGluing.val_finRotate_iterate, Nat.add_mod_mod,
      show (i : ℕ) + (a + G.numSides q - i) = a + G.numSides q by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt a.isLt]

/-- No side is listed twice. -/
theorem DiscMarking.nodup_sides (p : G.Face) : (D.sides p).Nodup := by
  obtain ⟨i, hi⟩ := D.exists_firstSide p
  refine List.Nodup.map_on ?_ List.nodup_range
  intro j hj j' hj' h
  rw [hi, PolygonGluing.next_iterate_side, PolygonGluing.next_iterate_side,
    EmbeddingLike.apply_eq_iff_eq] at h
  have h' := congrArg Fin.val (eq_of_heq (Sigma.mk.inj h).2)
  rw [PolygonGluing.val_finRotate_iterate, PolygonGluing.val_finRotate_iterate] at h'
  exact (Nat.ModEq.add_left_cancel' _ h').eq_of_lt_of_lt (List.mem_range.1 hj)
      (List.mem_range.1 hj')

end Canon.TuraevViro
