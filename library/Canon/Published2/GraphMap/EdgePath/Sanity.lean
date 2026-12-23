import Canon.CombinatorialMap.Basic
import Canon.Lemmas.Links2.Graph.EdgePath
import Canon.Lemmas.Links2.Graph.Examples
import Canon.Published2.GraphMap.EdgePath
import Mathlib.Combinatorics.Quiver.Path

/-!
# Tests for edge paths

The edges of a triangle form an edge path around it, and two of them that do not meet head to tail
form none.  Edge paths are cut, joined and run backwards; a path is reduced exactly if no edge in it
is followed at once by its reverse, as the commutator of two loops is.  Edge paths are the paths of
the quiver of oriented edges, and on a combinatorial map they are its edge paths.
-/

namespace Published2.Graph.EdgePathSanity

/-- Example. The three edges run around the triangle and back to the first vertex. -/
theorem isEdgePath_around :
    IsEdgePath triangle 0 [(0, true), (1, true), (2, true)] 0 := by
  simp [IsEdgePath, triangle, LinkGraph.source]

/-- Non-example. The edge from `0` to `1` cannot be followed by the edge from `2` to `0`. -/
theorem not_isEdgePath (x y : Fin 3) : ¬ IsEdgePath triangle x [(0, true), (2, true)] y := by
  rintro ⟨-, h, -⟩
  simp [triangle, LinkGraph.source] at h

/-- Value. From the vertex `0` the edge `0` leads to `1` and not to `0` or `2`. -/
theorem isEdgePath_edge_iff (y : Fin 3) : IsEdgePath triangle 0 [(0, true)] y ↔ y = 1 := by
  simp only [IsEdgePath, triangle, LinkGraph.source, Bool.not_true, if_true, zero_add]
  exact ⟨fun h => h.2.symm, fun h => ⟨rfl, h.symm⟩⟩

/-- Example. The path once around the triangle is reduced. -/
theorem isReduced_around : IsReduced triangle [(0, true), (1, true), (2, true)] := by
  simp [IsReduced, triangle]

/-- Non-example. There and back along one edge is an edge path, but not reduced. -/
theorem not_isReduced_back :
    IsEdgePath triangle 0 [(0, true), (0, false)] 0 ∧
      ¬ IsReduced triangle [(0, true), (0, false)] := by
  simp [IsEdgePath, IsReduced, triangle, LinkGraph.source]

/-- Example. On the rose with two petals the commutator of the petals is a reduced path, although it
runs over each of them in both directions. -/
theorem isReduced_commutator :
    IsReduced (rose Bool) [(false, true), (true, true), (false, false), (true, false)] := by
  simp [IsReduced, rose]

/-- Value. The inverse of the path from `0` over `1` to `2`. -/
theorem inverse_two :
    inverse triangle [(0, true), (1, true)] = [(1, false), (0, false)] := rfl

variable {V L : Type*} (Γ : LinkGraph V L)

/-- Property. A list is an edge path exactly if it can be cut, at any place, into one edge path and
another that starts at its end. -/
theorem isEdgePath_append_iff {x z : V} (p q : List L) :
    IsEdgePath Γ x (p ++ q) z ↔ ∃ y, IsEdgePath Γ x p y ∧ IsEdgePath Γ y q z :=
  isEdgePath_append Γ

/-- Property. The inverse of a path leads back, and its inverse is the path. -/
theorem inverse_spec {x y : V} (p : List L) :
    (IsEdgePath Γ y (inverse Γ p) x ↔ IsEdgePath Γ x p y) ∧ inverse Γ (inverse Γ p) = p :=
  ⟨⟨fun h => inverse_inverse Γ p ▸ h.inverse, fun h => h.inverse⟩, inverse_inverse Γ p⟩

/-- Property. A path of length zero stays at its vertex. -/
theorem isEdgePath_nil_iff (x y : V) : IsEdgePath Γ x [] y ↔ x = y := Iff.rfl

/-- Property. A path is reduced exactly if no edge in it is followed at once by its reverse. -/
theorem isReduced_iff (p : List L) :
    IsReduced Γ p ↔ ∀ (q : List L) (e : L) (r : List L), p ≠ q ++ e :: Γ.reverse e :: r := by
  rw [IsReduced, List.isChain_iff_forall_rel_of_append_cons_cons]
  exact ⟨fun h q e r hp => h hp rfl, fun h a b l₁ l₂ hp hb => h l₁ a l₂ (hb ▸ hp)⟩

/-- Property. The inverse of a reduced path is reduced. -/
theorem isReduced_inverse_iff (p : List L) : IsReduced Γ (inverse Γ p) ↔ IsReduced Γ p := by
  have key : ∀ p : List L, IsReduced Γ p → IsReduced Γ (inverse Γ p) := fun p h => by
    rw [IsReduced, inverse, List.isChain_reverse, List.isChain_map]
    refine List.IsChain.imp (fun a b hab hba => hab ?_) h
    rw [hba, Γ.reverse_reverse]
  exact ⟨fun h => inverse_inverse Γ p ▸ key _ h, key p⟩

/-- Give-back. On the darts of a combinatorial map the edge paths are the edge paths of the map. -/
theorem isEdgePath_iff_combinatorialMap {D V E F : Type*} [Finite D] (M : CombinatorialMapB D V E F)
    (γ : List D) (u w : V) :
    IsEdgePath ⟨M.flip, M.flip_flip, M.flip_ne, fun d => M.vert (M.flip d)⟩ u γ w ↔
      M.IsPath γ u w := by
  induction γ generalizing u with
  | nil => rfl
  | cons d γ ih =>
    simp only [IsEdgePath, CombinatorialMapB.IsPath, ih, LinkGraph.source, M.flip_flip]

/-- The vertices of a graph, as the vertices of a quiver whose arrows are the oriented edges. -/
def QuiverVertex (_ : LinkGraph V L) : Type _ := V

instance : Quiver (QuiverVertex Γ) := ⟨fun x y => {e : L // Γ.source e = x ∧ Γ.target e = y}⟩

/-- The oriented edges along a path of the quiver. -/
def edges {x : QuiverVertex Γ} : {y : QuiverVertex Γ} → Quiver.Path x y → List L
  | _, .nil => []
  | _, .cons p e => edges p ++ [e.1]

/-- Give-back. The edge paths are the paths of the quiver of oriented edges. -/
theorem isEdgePath_iff_quiverPath (x y : QuiverVertex Γ) (p : List L) :
    IsEdgePath Γ x p y ↔ ∃ q : Quiver.Path x y, edges Γ q = p := by
  constructor
  · induction p using List.reverseRecOn generalizing y with
    | nil => rintro rfl; exact ⟨.nil, rfl⟩
    | append_singleton p e ih =>
      intro h
      obtain ⟨z, hp, he⟩ := (isEdgePath_append Γ).1 h
      obtain ⟨q, rfl⟩ := ih z hp
      exact ⟨.cons q ⟨e, he⟩, rfl⟩
  · rintro ⟨q, rfl⟩
    induction q with
    | nil => rfl
    | cons q e ih => exact (isEdgePath_append Γ).2 ⟨_, ih, e.2⟩

end Published2.Graph.EdgePathSanity
