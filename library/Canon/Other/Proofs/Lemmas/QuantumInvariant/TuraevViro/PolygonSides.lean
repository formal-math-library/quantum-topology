import Canon.Other.Proofs.Lemmas.QuantumInvariant.TuraevViro.DiscSides
import Canon.Other.Proofs.QuantumInvariant.TuraevViro.CellEvaluation
import Canon.Other.Proofs.QuantumInvariant.TuraevViro.CylinderWords

/-!
# The sides of a polygon without discs

The list of sides read from the side numbered `0` lists every side of the polygon once, and each
ends where the following one starts, the last where the first starts.
-/

namespace Canon.TuraevViro

variable (G : PolygonGluing)

/-- Without discs the list of sides starts at the side numbered `0`. -/
theorem empty_firstSide (p : G.Face) :
    (default : DiscMarking G Empty).firstSide p = G.side ⟨p, ⟨0, G.numSides_pos p⟩⟩ := by
  unfold DiscMarking.firstSide
  cases Function.partialInv (fun a => ((default : DiscMarking G Empty).start a).1) p with
  | none => rfl
  | some a => exact a.elim

/-- Iterating the step to the following side from the side numbered `0`. -/
theorem next_iterate_side (p : G.Face) {j : ℕ} (hj : j < G.numSides p) :
    (⇑G.next)^[j] (G.side ⟨p, ⟨0, G.numSides_pos p⟩⟩) = G.side ⟨p, ⟨j, hj⟩⟩ := by
  rw [G.next_iterate_side]
  congr 2
  exact Fin.ext (by rw [PolygonGluing.val_finRotate_iterate]; simp [Nat.mod_eq_of_lt hj])

/-- The sides of a polygon in order. -/
theorem polygonSides_eq (p : G.Face) :
    polygonSides G p = List.ofFn fun i => G.side ⟨p, i⟩ := by
  refine List.ext_getElem (by simp [DiscMarking.sides]) fun j h₁ h₂ => ?_
  simp [DiscMarking.sides, empty_firstSide, next_iterate_side G p (by simpa using h₂)]

/-- Every side of a polygon is listed, and only those. -/
theorem mem_polygonSides {p : G.Face} {d : G.Edge × Bool} :
    d ∈ polygonSides G p ↔ (G.side.symm d).1 = p :=
  DiscMarking.mem_sides_iff _ p d

/-- No side is listed twice. -/
theorem nodup_polygonSides (p : G.Face) : (polygonSides G p).Nodup :=
  DiscMarking.nodup_sides _ p

/-- A polygon has at least one side. -/
theorem polygonSides_ne_nil (p : G.Face) : polygonSides G p ≠ [] := by
  rw [polygonSides_eq]
  exact List.ne_nil_of_length_pos (by simpa using G.numSides_pos p)

/-- Consecutive sides meet. -/
theorem isChain_polygonSides (p : G.Face) :
    (polygonSides G p).IsChain fun a b => G.origin (G.reverse a) = G.origin b := by
  rw [List.isChain_iff_getElem]
  intro i hi
  have hi' : i + 1 < G.numSides p := by simpa [polygonSides_eq] using hi
  simp only [polygonSides, DiscMarking.sides, List.getElem_map, List.getElem_range,
    Function.iterate_succ_apply']
  exact G.origin_reverse _

/-- The last side ends where the first starts. -/
theorem origin_reverse_getLast_polygonSides (p : G.Face) :
    G.origin (G.reverse ((polygonSides G p).getLast (polygonSides_ne_nil G p))) =
      G.origin ((polygonSides G p).head (polygonSides_ne_nil G p)) := by
  have : NeZero (G.numSides p) := ⟨(G.numSides_pos p).ne'⟩
  simp only [polygonSides_eq, List.getLast_ofFn, List.head_ofFn]
  rw [G.origin_reverse, PolygonGluing.next_side, finRotate_apply]
  congr 3
  ext
  simp [Fin.val_add, Nat.sub_add_cancel (G.numSides_pos p)]

end Canon.TuraevViro
