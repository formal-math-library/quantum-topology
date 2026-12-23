import Canon.Lemmas.Links2.Graph.Cayley
import Canon.Published2.Graph.Cayley
import Canon.Published2.Graph.Tree
import Mathlib.Combinatorics.SimpleGraph.Cayley
import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# Tests of the Cayley graph of a group
-/

namespace Published2.Graph.CayleySanity

open Equiv

variable {ι G : Type*} [Group G] {ν : ι → G}

/-- Two distinct vertices are joined by an edge if and only if they are adjacent in Mathlib's Cayley
graph. -/
theorem mulCayley_adj_iff {g h : G} : (SimpleGraph.mulCayley (Set.range ν)).Adj g h ↔
    g ≠ h ∧ ∃ e, (cayley ν).source e = g ∧ (cayley ν).target e = h := by
  rw [SimpleGraph.mulCayley_adj']
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨a, rfl⟩, h1 | h1⟩
    · exact ⟨(g, a, true), by simp, h1⟩
    · exact ⟨(h, a, false), by simpa using h1.symm, rfl⟩
  · rintro ⟨⟨k, a, _ | _⟩, rfl, rfl⟩
    · exact ⟨_, ⟨a, rfl⟩, .inr (by simp)⟩
    · exact ⟨_, ⟨a, rfl⟩, .inl (by simp)⟩

/-- In the symmetric group on three letters the edge of the transposition `(1 2)` at the
transposition `(0 1)` ends at their product in this order, a cycle of length three. -/
theorem target_perm :
    (cayley fun _ : Unit => swap (1 : Fin 3) 2).target (swap 0 1, (), true) 2 = 0 := by
  decide

/-- The graph is connected if and only if the elements generate the group. -/
theorem exists_isEdgePath_iff :
    (∀ g h, ∃ p, IsEdgePath (cayley ν) g p h) ↔ Subgroup.closure (Set.range ν) = ⊤ := by
  constructor
  · refine fun H => top_le_iff.1 fun h _ => ?_
    obtain ⟨p, hp⟩ := H 1 h
    suffices ∀ g, g ∈ Subgroup.closure (Set.range ν) → IsEdgePath (cayley ν) g p h →
      h ∈ Subgroup.closure (Set.range ν) from this 1 (one_mem _) hp
    clear hp
    induction p with
    | nil => exact fun g hg hp => (show g = h from hp) ▸ hg
    | cons e p ih =>
      obtain ⟨k, a, b⟩ := e
      have ha : ν a ∈ Subgroup.closure (Set.range ν) := Subgroup.subset_closure ⟨a, rfl⟩
      rintro g hg ⟨rfl, hp⟩
      refine ih _ ?_ hp
      cases b
      · simpa [Subgroup.mul_mem_cancel_right _ ha] using hg
      · simpa [Subgroup.mul_mem_cancel_right _ ha] using hg
  · intro H g h
    obtain ⟨w, hw⟩ := FreeGroup.lift_surjective_iff_closure_range_eq_top.2 H (g⁻¹ * h)
    induction w using Quot.inductionOn with | _ w
    have := isEdgePath_cayleyPath ν g w
    rw [show FreeGroup.lift ν (.mk w) = g⁻¹ * h from hw, mul_inv_cancel_left] at this
    exact ⟨_, this⟩

/-- The edge path of a word leads from `g` to the product of `g` and the value of the word. -/
theorem isEdgePath_cayleyPath_lift (g : G) (w : List (ι × Bool)) :
    IsEdgePath (cayley ν) g (cayleyPath ν g w) (g * FreeGroup.lift ν (.mk w)) :=
  isEdgePath_cayleyPath ν g w

/-- In the group of the integers, the path of the word `a a a⁻¹` from `0` runs from `0` to `1` and
to `2`, and then back to `1`. -/
theorem cayleyPath_int : cayleyPath (fun _ : Unit => Multiplicative.ofAdd (1 : ℤ)) 1
    [((), true), ((), true), ((), false)] =
      [(.ofAdd 0, (), true), (.ofAdd 1, (), true), (.ofAdd 1, (), false)] := by
  decide

/-- Every edge path from `g` is the edge path of a single word, that of the labels of its edges. -/
theorem existsUnique_eq_cayleyPath {g h : G} {p : List (G × ι × Bool)}
    (hp : IsEdgePath (cayley ν) g p h) : ∃! w, p = cayleyPath ν g w := by
  simp [eq_cayleyPath_iff hp]

/-- The Cayley graph of a free group relative to its free generators is a tree. -/
theorem isTree_freeGroup : IsTree (cayley (FreeGroup.of : ι → FreeGroup ι)) where
  nonempty := ⟨1⟩
  exists_isEdgePath := exists_isEdgePath_iff.2 (FreeGroup.closure_range_of ι)
  eq_nil {g p} hp hr := by
    classical
    have h := isEdgePath_cayleyPath FreeGroup.of g (p.map (·.2))
    rw [← (eq_cayleyPath_iff hp _).2 rfl] at h
    have h1 := hp.right_unique _ h
    rw [FreeGroup.lift_of_eq_id, MonoidHom.id_apply, left_eq_mul, ← FreeGroup.toWord_eq_nil_iff,
      FreeGroup.toWord_mk, (isReduced_map_snd hp hr).reduce_eq] at h1
    exact List.map_eq_nil_iff.1 h1

end Published2.Graph.CayleySanity
