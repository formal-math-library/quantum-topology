import Canon.Lemmas.Links2.Graph.SmallMaps
import Canon.Published2.GraphRealization.Map
import Canon.Published2.GraphRealization.Space.Sanity

/-!
# Tests for the continuous map of a map of graphs

The map runs at constant speed over the edge path of every edge, and this determines it.  The
identity is realized by the identity, and the map that runs twice around a loop by the doubling of
the circle.
-/

namespace Published2.GraphMap.RealizeSanity

open Graph Realization unitInterval

variable {V L W K : Type*} {Γ : LinkGraph V L} {Δ : LinkGraph W K} (f : GraphMap Γ Δ)

/-- A vertex is mapped to its image. -/
theorem realize_vertex (v : V) : f.realize (vertex Γ v) = vertex Δ (f.onVertex v) := rfl

/-- An edge whose edge path has length zero is mapped to a vertex. -/
theorem realize_of_eq_nil {e : L} (he : f.onEdge e = []) (t : I) :
    f.realize (edgePoint Γ e t) = vertex Δ (f.onVertex (Γ.source e)) := by
  change motion Δ _ (f.onEdge e) _ = _
  rw [he]
  rfl

/-- **Constant speed.**  If the edge path of an edge has `n` edges, then the map runs along the edge
number `i` of this path in the time from `i / n` to `(i + 1) / n`. -/
theorem realize_edgePoint {e : L} {i : ℕ} (hi : i < (f.onEdge e).length) {t s : I}
    (ht : (t : ℝ) = (i + s) / (f.onEdge e).length) :
    f.realize (edgePoint Γ e t) = edgePoint Δ (f.onEdge e)[i] s := by
  refine Eq.trans ?_ (motion_add (f.isEdgePath_onEdge e) hi s)
  have h : ((f.onEdge e).length : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ne_zero_of_lt hi)
  exact congrArg (motion Δ _ (f.onEdge e)) (by rw [ht, mul_div_cancel₀ _ h])

/-- The identity map of a graph is realized by the identity. -/
theorem realize_id : (GraphMap.id Γ).realize = ContinuousMap.id _ := by
  ext x
  rcases exists_eq x with ⟨v, rfl⟩ | ⟨e, t, rfl⟩
  · rfl
  · exact realize_edgePoint (GraphMap.id Γ) (e := e) (i := 0) zero_lt_one (by simp [GraphMap.id])

/-- **Example.**  The map `a ↦ a b`, `b ↦ a` of the rose with two petals runs along `a` in the first
half of the time on `a`, and along `b` in the second half. -/
theorem realize_positiveMap : ∀ t u : I, (u : ℝ) = t / 2 →
    positiveMap.realize (edgePoint _ (false, true) u) = edgePoint _ (false, true) t ∧
      positiveMap.realize (edgePoint _ (false, false) u) = edgePoint _ (true, false) t := by
  intro t u hu
  constructor
  · exact realize_edgePoint positiveMap (i := 0) (e := (false, true)) two_pos
      (by simp [positiveMap, hu])
  · exact realize_edgePoint positiveMap (i := 0) (e := (false, false)) two_pos
      (by simp [positiveMap, hu])

/-- The self-map of a loop that runs twice around it. -/
def twice : GraphMap (rose Unit) (rose Unit) where
  onVertex v := v
  onEdge e := [e, e]
  isEdgePath_onEdge _ := isEdgePath_rose _ _ _
  onEdge_reverse _ := rfl

/-- **Example.**  The map that runs twice around a loop is the doubling of the circle. -/
theorem realize_twice : ∃ h : Realization (rose Unit) ≃ₜ AddCircle (1 : ℝ),
    ∀ x, h (twice.realize x) = 2 • h x := by
  obtain ⟨h, hh⟩ := RealizationSanity.exists_homeomorph_loop
  refine ⟨h, fun x => ?_⟩
  obtain ⟨t, -, rfl⟩ := RealizationSanity.exists_edgePoint_loop x
  rw [hh, ← AddCircle.coe_nsmul]
  rcases le_total (t : ℝ) (1 / 2) with ht | ht
  · rw [realize_edgePoint twice (i := 0) (s := ⟨2 * t, by linarith [t.2.1], by linarith⟩) two_pos
      (by simp [twice])]
    exact (hh _).trans (by simp)
  · rw [realize_edgePoint twice (i := 1) (s := ⟨2 * t - 1, by linarith, by linarith [t.2.2]⟩)
      one_lt_two (by simp [twice])]
    refine (hh _).trans ?_
    rw [AddCircle.coe_sub, AddCircle.coe_period, sub_zero, two_nsmul, two_mul]

end Published2.GraphMap.RealizeSanity
