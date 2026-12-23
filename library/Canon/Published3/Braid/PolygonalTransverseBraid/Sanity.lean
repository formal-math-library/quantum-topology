/-
Tests for transverse closed braids made of straight edges.
-/
import Canon.Published3.Braid.PolygonalTransverseBraid
import Canon.Lemmas.Diagram.PolygonExamples

/-!
# Tests for `Published3.IsPolygonalTransverseBraid`

* Both forms are constant along an edge, so the conditions are inequalities between the ends of the
  edges.
* The polygons form a polygonal link in the library's sense, `Knot.IsPolygonalLink`, which does not
  meet the axis; each of them has at least three vertices.
* Example: a flat triangle around the axis.
* Non-examples: the same triangle run backwards, which winds the other way, a triangle around the
  axis with an edge that goes down too steeply, which is a closed braid but not transverse, and the
  flat triangle taken twice, which is no link.
* Every polygonal closed braid becomes transverse when it is flattened enough.
-/

namespace Published3.PolygonalTransverseBraidSanity

open Diagram Knot PolygonWitness PolygonExamples

/-- The forms `x dy - y dx` and `dz + x dy - y dx` on the direction of an edge from `a` to `b`, at a
point `p` of the edge. -/
theorem forms_of_mem_segment {a b p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ segment ℝ a b) :
    p 0 * (b - a) 1 - p 1 * (b - a) 0 = a 0 * b 1 - a 1 * b 0 ∧
      standardContactForm p (b - a) = b 2 - a 2 + (a 0 * b 1 - a 1 * b 0) := by
  obtain ⟨s, t, -, -, hst, rfl⟩ := hp
  obtain rfl : s = 1 - t := by linarith
  constructor
  · simp
    ring
  · simp [standardContactForm]
    ring

/-- Property. Only the ends of the edges count: the edge from `a` to `b` winds counterclockwise when
`a₀ b₁ - a₁ b₀` is positive, and it is transverse when it does not go down by more than this
number. -/
theorem isPolygonalTransverseBraid_iff {k : ℕ} {m : Fin k → ℕ}
    (v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)) :
    IsPolygonalTransverseBraid v ↔ Set.InjOn (polygonPoint v) (Set.univ ×ˢ Set.Ico (0 : ℝ) 1) ∧
      ∀ (j : Fin k) (i : Fin (m j + 1)), 0 < v j i 0 * v j (i + 1) 1 - v j i 1 * v j (i + 1) 0 ∧
        v j i 2 - v j (i + 1) 2 < v j i 0 * v j (i + 1) 1 - v j i 1 * v j (i + 1) 0 := by
  refine and_congr_right fun _ => forall_congr' fun j => forall_congr' fun i => ⟨fun h => ?_,
    fun h p hp => ?_⟩
  · have h' := h _ (left_mem_segment ℝ _ _)
    obtain ⟨e1, e2⟩ := forms_of_mem_segment (left_mem_segment ℝ (v j i) (v j (i + 1)))
    rw [e1, e2] at h'
    exact ⟨h'.1, by linarith [h'.2]⟩
  · obtain ⟨e1, e2⟩ := forms_of_mem_segment hp
    rw [e1, e2]
    exact ⟨h.1, by linarith [h.2]⟩

/-- Property. The polygons form a polygonal link. -/
theorem isPolygonalLink {k : ℕ} {m : Fin k → ℕ}
    {v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)}
    (h : IsPolygonalTransverseBraid v) :
    IsPolygonalLink (polygonCarrier v) k := by
  refine ⟨fun j => polygonPath (v j) '' (Set.univ ×ˢ Set.Ico (0 : ℝ) 1),
    fun j => ⟨m j, v j, ?_, rfl⟩,
    fun j j' hj => ?_, ?_⟩
  · rintro ⟨i, s⟩ hp ⟨i', s'⟩ hq e
    have e' : polygonPoint v (⟨j, i⟩, s) = polygonPoint v (⟨j, i'⟩, s') := e
    have := h.1 ⟨trivial, hp.2⟩ ⟨trivial, hq.2⟩ e'
    simpa using this
  · refine Set.disjoint_left.2 ?_
    rintro x ⟨⟨i, s⟩, hp, hx⟩ ⟨⟨i', s'⟩, hq, hx'⟩
    have e' : polygonPoint v (⟨j, i⟩, s) = polygonPoint v (⟨j', i'⟩, s') := hx.trans hx'.symm
    exact hj (congrArg (fun p => p.1.1) (h.1 ⟨trivial, hp.2⟩ ⟨trivial, hq.2⟩ e'))
  · ext x
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨⟨⟨j, i⟩, s⟩, hp, hx⟩
      exact ⟨j, (i, s), ⟨trivial, hp.2⟩, hx⟩
    · rintro ⟨j, ⟨i, s⟩, hp, hx⟩
      exact ⟨(⟨j, i⟩, s), ⟨trivial, hp.2⟩, hx⟩

/-- Property. The link does not meet the axis. -/
theorem ne_zero_of_mem_polygonCarrier {k : ℕ} {m : Fin k → ℕ}
    {v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)} (h : IsPolygonalTransverseBraid v)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ polygonCarrier v) : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
  obtain ⟨⟨⟨j, i⟩, s⟩, hp, rfl⟩ := hx
  have hs : polygonPoint v (⟨j, i⟩, s) ∈ segment ℝ (v j i) (v j (i + 1)) := by
    rw [segment_eq_image_lineMap]
    exact ⟨s, ⟨hp.2.1, hp.2.2.le⟩, rfl⟩
  have h' := (h.2 j i _ hs).1
  by_contra hc
  push Not at hc
  rw [hc.1, hc.2] at h'
  simp at h'

/-- Property. A polygon that winds around the axis has at least three vertices. -/
theorem two_le_length {k : ℕ} {m : Fin k → ℕ}
    {v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)} (h : IsPolygonalTransverseBraid v)
    (j : Fin k) : 2 ≤ m j := by
  have h' := fun i => (((isPolygonalTransverseBraid_iff v).1 h).2 j i).1
  generalize v j = u at h'
  generalize m j = l at u h'
  match l with
  | 0 =>
    have h0 := h' 0
    have e : (0 + 1 : Fin (0 + 1)) = 0 := rfl
    rw [e] at h0
    linarith
  | 1 =>
    have h0 := h' 0
    have h1 := h' 1
    have e : (1 + 1 : Fin (1 + 1)) = 0 := rfl
    rw [e] at h1
    rw [zero_add] at h0
    linarith
  | l + 2 => omega

/-- The triangle with vertices `(1, 0, 0)`, `(0, 1, -h)`, `(-1, -1, 0)`, which winds around the axis
once. -/
def axisTriangle (h : ℝ) : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[1, 0, 0], !₂[0, 1, -h], !₂[-1, -1, 0]]

/-- No two distinct points of the triangle lie above each other. -/
theorem axisTriangle_injOn (h : ℝ) :
    Set.InjOn (polygonPoint (single (axisTriangle h))) (Set.univ ×ˢ Set.Ico (0 : ℝ) 1) := by
  rintro ⟨⟨j, i⟩, s⟩ hp ⟨⟨j', i'⟩, s'⟩ hq e
  obtain rfl : j = j' := Subsingleton.elim _ _
  obtain ⟨hs0, hs1⟩ := hp.2
  obtain ⟨hs0', hs1'⟩ := hq.2
  have h0 : polygonPath (axisTriangle h) (i, s) 0 = polygonPath (axisTriangle h) (i', s') 0 :=
    congrArg (fun x => x 0) e
  have h1 : polygonPath (axisTriangle h) (i, s) 1 = polygonPath (axisTriangle h) (i', s') 1 :=
    congrArg (fun x => x 1) e
  rw [polygonPath_apply, polygonPath_apply] at h0 h1
  have key : i = i' ∧ s = s' := by
    simp only at hs0 hs1 hs0' hs1'
    fin_cases i <;> fin_cases i' <;> simp [axisTriangle] at h0 h1 <;>
      first
      | exact ⟨rfl, by linarith⟩
      | (exfalso; linarith)
  rw [key.1, key.2]

/-- Example and non-example. The triangle `(1, 0, 0)`, `(0, 1, -h)`, `(-1, -1, 0)` winds once around
the axis.  It is transverse exactly for `|h| < 1`: otherwise its first or its second edge goes down
too steeply. -/
theorem isPolygonalTransverseBraid_axisTriangle (h : ℝ) :
    IsPolygonalTransverseBraid (single (axisTriangle h)) ↔ |h| < 1 := by
  rw [isPolygonalTransverseBraid_iff, abs_lt]
  refine ⟨fun H => ?_, fun H => ⟨axisTriangle_injOn h, fun j i => ?_⟩⟩
  · have h0 := (H.2 0 0).2
    have h1 := (H.2 0 1).2
    simp [axisTriangle] at h0 h1
    constructor <;> linarith
  · fin_cases i <;> simp [axisTriangle] <;> linarith

/-- Non-example. The flat triangle run backwards winds clockwise around the axis. -/
theorem not_isPolygonalTransverseBraid_backwards :
    ¬ IsPolygonalTransverseBraid (single (axisTriangle 0 ∘ Fin.rev)) := by
  intro h
  have h0 := (((isPolygonalTransverseBraid_iff _).1 h).2 0 0).1
  simp [axisTriangle, Fin.rev] at h0
  norm_num at h0

/-- Non-example. The flat triangle taken twice is no link. -/
theorem not_isPolygonalTransverseBraid_twice :
    ¬ IsPolygonalTransverseBraid (k := 2) (m := fun _ => 2) fun _ => axisTriangle 0 := by
  intro h
  have e : polygonPoint (k := 2) (m := fun _ => 2) (fun _ => axisTriangle 0) (⟨0, 0⟩, 0) =
      polygonPoint (k := 2) (m := fun _ => 2) (fun _ => axisTriangle 0) (⟨1, 0⟩, 0) := rfl
  have := congrArg (fun p => p.1.1) (h.1 ⟨trivial, le_rfl, one_pos⟩ ⟨trivial, le_rfl, one_pos⟩ e)
  exact absurd this (by decide)

/-- Property of the source. A polygonal link that winds counterclockwise around the axis becomes
transverse when its heights are multiplied by a small positive number. -/
theorem exists_isPolygonalTransverseBraid_flattened {k : ℕ} {m : Fin k → ℕ}
    (v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3))
    (hv : Set.InjOn (polygonPoint v) (Set.univ ×ˢ Set.Ico (0 : ℝ) 1))
    (h : ∀ (j : Fin k) (i : Fin (m j + 1)), 0 < v j i 0 * v j (i + 1) 1 - v j i 1 * v j (i + 1) 0) :
    ∃ ε : ℝ, 0 < ε ∧
      IsPolygonalTransverseBraid fun j i => !₂[v j i 0, v j i 1, ε * v j i 2] := by
  have hε : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ (j : Fin k) (i : Fin (m j + 1)),
      ε * v j i 2 - ε * v j (i + 1) 2 < v j i 0 * v j (i + 1) 1 - v j i 1 * v j (i + 1) 0 := by
    refine Filter.eventually_all.2 fun j => Filter.eventually_all.2 fun i => ?_
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    refine ContinuousAt.eventually_lt (by fun_prop) continuousAt_const ?_
    simpa using h j i
  obtain ⟨ε, h1, h0⟩ := (hε.and self_mem_nhdsWithin).exists
  refine ⟨ε, h0, (isPolygonalTransverseBraid_iff _).2
    ⟨fun p hp q hq e => hv hp hq ?_, fun j i => ?_⟩⟩
  · have e' : ∀ (r : (Σ j : Fin k, Fin (m j + 1)) × ℝ), polygonPoint
        (fun j i => (!₂[v j i 0, v j i 1, ε * v j i 2] : EuclideanSpace ℝ (Fin 3))) r =
        !₂[polygonPoint v r 0, polygonPoint v r 1, ε * polygonPoint v r 2] := fun r => by
      ext c
      rw [polygonPoint, polygonPath_apply]
      fin_cases c <;> simp [polygonPoint, polygonPath_apply]
      ring
    rw [e', e'] at e
    ext c
    have ec := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x c) e
    fin_cases c
    · simpa using ec
    · simpa using ec
    · simpa [h0.ne'] using ec
  · exact ⟨by simpa using h j i, by simpa using h1 j i⟩

end Published3.PolygonalTransverseBraidSanity
