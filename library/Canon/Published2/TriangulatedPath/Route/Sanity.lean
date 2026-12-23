/-
Tests for the routes and the cutting sequences of paths in triangulated surfaces.
-/
import Canon.Lemmas.Links2.TriangulatedPath.Route
import Canon.Published2.TriangulatedPath.Route
import Canon.Surface.IdealTriangulation.Witnesses.Square
import Canon.Surface.IdealTriangulation.Witnesses.Triangle

/-!
# Tests for `Published2.TriangulatedPath.HasRoute` and `cuttingSequence`

* A path has one route at most. A constant path has none, and neither has a path that starts inside
  a face.
* In a surface with a single triangle and three different sides every route has one step.
* The segment between two sides of the ideal triangle, and a path across the diagonal of the square.
* The reversed path has the reversed cutting sequence, with the opposite signs.
-/

namespace Published2

namespace TriangulatedPath

namespace RouteSanity

open Surface Set

variable {S : Type*} [TopologicalSpace S] {F E : Type*} {T : IdealTriangulation S F E}

/-- Property. A path has one route at most. -/
theorem route_unique {x y : S} {γ : Path x y} {l l' : List (F × Fin 3 × Fin 3)} (h : HasRoute T γ l)
    (h' : HasRoute T γ l') : l = l' :=
  h.unique h'

/-- Property. A path with a route starts on the first edge of the route. -/
theorem source_mem {x y : S} {γ : Path x y} {s : F × Fin 3 × Fin 3} {l : List (F × Fin 3 × Fin 3)}
    (h : HasRoute T γ (s :: l)) : x ∈ T.edgeSet (T.side s.1 s.2.1) :=
  h.source_mem

/-- Non-example. A constant path has no route. -/
theorem not_hasRoute_refl (x : S) (l : List (F × Fin 3 × Fin 3)) :
    ¬ HasRoute T (Path.refl x) l := by
  intro h
  obtain ⟨-, t, δ, t0, t1, H⟩ := h
  rcases Nat.eq_zero_or_pos l.length with h0 | h0
  · rw [h0, t0] at t1
    exact zero_ne_one t1
  obtain ⟨h1, -, h3, -, h5, h6⟩ := H 0 h0
  obtain ⟨r, hr⟩ := exists_between h1
  have h := (h6 r (Ioo_subset_Icc_self hr)).trans (h6 _ ⟨le_rfl, h1.le⟩).symm
  exact T.faceMap_notMem_edgeSet_of_pos (h5 r hr) _ (h ▸ T.faceMap_mem_edgeSet h3)

/-- Non-example. A path that starts inside a face has no route. -/
theorem not_hasRoute_of_pos {f : F} {p : idealTriangle} (hp : ∀ k, 0 < (p : Fin 3 → ℝ) k) {y : S}
    (γ : Path (T.faceMap f p) y) (l : List (F × Fin 3 × Fin 3)) : ¬ HasRoute T γ l := by
  intro h
  exact T.faceMap_notMem_edgeSet_of_pos hp _ h.source_mem

/-- Value. In a surface with a single triangle and three different sides every route has one step.
-/
theorem length_eq_one {T : IdealTriangulation S Unit (Fin 3)} (hT : T.side = fun _ k => k) {x y : S}
    {γ : Path x y} {l : List (Unit × Fin 3 × Fin 3)} (h : HasRoute T γ l) : l.length = 1 := by
  rcases l with - | ⟨s, - | ⟨s', l⟩⟩
  · exact absurd rfl h.ne_nil
  · rfl
  · obtain ⟨h1, h2⟩ := (List.isChain_cons_cons.1 h.1).1
    rw [hT] at h1
    exact absurd (Prod.ext (Subsingleton.elim _ _) h1) h2

/-- Value. The image in a face of the segment from the middle of its side `a` to the middle of
another side `b` has the route that consists of the step from `a` to `b`. -/
theorem hasRoute_face (T : IdealTriangulation S F E) (f : F) {a b : Fin 3} (hab : a ≠ b) :
    HasRoute T ((trianglePath (triangleMid a) (triangleMid b)).map (T.continuous_faceMap f))
      [(f, a, b)] :=
  hasRoute_segment f (sideAt_add_two a _) (sideAt_add_two b _) hab

/-- The path in the square cut along its diagonal that leads from the midpoint of the bottom side
across the diagonal to the midpoint of the left side. -/
noncomputable def squarePath : Path (IdealTriangulation.square.sideMid (0, 0))
    (IdealTriangulation.square.sideMid (1, 2)) :=
  ((trianglePath (triangleMid 0) (triangleMid 2)).map
    (IdealTriangulation.square.continuous_faceMap 0)).trans
    (((trianglePath (triangleMid 0) (triangleMid 2)).map
      (IdealTriangulation.square.continuous_faceMap 1)).cast
      (IdealTriangulation.square.sideMid_eq (s := (0, 2)) (s' := (1, 0)) (by decide) rfl) rfl)

/-- Example. This path passes through the two triangles of the square. -/
theorem hasRoute_squarePath :
    HasRoute IdealTriangulation.square squarePath [(0, 0, 2), (1, 0, 2)] :=
  (hasRoute_face _ 0 (by decide)).trans (hasRoute_face _ 1 (by decide))
    (by
      rintro s hs s' hs'
      obtain rfl := Option.some_inj.1 hs
      obtain rfl := Option.some_inj.1 hs'
      exact ⟨rfl, by decide⟩)

/-! ### Cutting sequences -/

/-- Value. A path that passes through one face only crosses no edge. -/
theorem cuttingSequence_singleton (T : IdealTriangulation S F E) (σ : E → F × Fin 3)
    (s : F × Fin 3 × Fin 3) : cuttingSequence T σ [s] = [] :=
  rfl

/-- Value. A path with two steps crosses one edge, in the positive direction if it leaves the first
face through the chosen side of this edge. -/
theorem cuttingSequence_pair (T : IdealTriangulation S F E) {σ : E → F × Fin 3}
    (s s' : F × Fin 3 × Fin 3) (h : σ (T.side s.1 s.2.2) = (s.1, s.2.2)) :
    cuttingSequence T σ [s, s'] = [(T.side s.1 s.2.2, 1)] :=
  congrArg (fun u => [(T.side s.1 s.2.2, u)]) (if_pos h)

/-- Value. The path in the square crosses the diagonal, in the positive direction if the diagonal is
oriented out of the first triangle and in the negative direction otherwise. -/
theorem cuttingSequence_square (σ : Fin 5 → Fin 2 × Fin 3) :
    (σ 0 = (0, 2) →
      cuttingSequence IdealTriangulation.square σ [(0, 0, 2), (1, 0, 2)] = [(0, 1)]) ∧
    (σ 0 = (1, 0) →
      cuttingSequence IdealTriangulation.square σ [(0, 0, 2), (1, 0, 2)] = [(0, -1)]) := by
  constructor
  · intro h
    exact congrArg (fun u => [(0, u)]) (if_pos h)
  · intro h
    exact congrArg (fun u => [(0, u)]) (if_neg (h ▸ by decide))

/-- Property. The reversed path crosses the same edges in the reverse order and in the opposite
directions. -/
theorem cuttingSequence_reverse {x y : S} {γ : Path x y} {l l' : List (F × Fin 3 × Fin 3)}
    {σ : E → F × Fin 3} (hσ : ∀ e, T.side (σ e).1 (σ e).2 = e) (h : HasRoute T γ l)
    (h' : HasRoute T γ.symm l') :
    cuttingSequence T σ l' = ((cuttingSequence T σ l).map fun p => (p.1, -p.2)).reverse := by
  classical
  obtain rfl := h'.unique h.symm
  have key : ∀ l : List (F × Fin 3 × Fin 3), l.IsChain (fun s s' =>
      T.side s.1 s.2.2 = T.side s'.1 s'.2.1 ∧ (s.1, s.2.2) ≠ (s'.1, s'.2.1)) →
      cuttingSequence T σ (l.map fun s => (s.1, s.2.2, s.2.1)).reverse =
        ((cuttingSequence T σ l).map fun p => (p.1, -p.2)).reverse := by
    intro l hl
    rw [cuttingSequence, List.dropLast_reverse, List.map_reverse]
    refine congrArg List.reverse ?_
    induction l with
    | nil => rfl
    | cons s l ih =>
      rcases l with - | ⟨s', l⟩
      · rfl
      obtain ⟨⟨h1, h2⟩, h3⟩ := List.isChain_cons_cons.1 hl
      refine congrArg₂ List.cons (Prod.ext h1.symm ?_) (ih h3)
      show (if σ (T.side s'.1 s'.2.1) = (s'.1, s'.2.1) then (1 : ℤˣ) else -1) =
        -(if σ (T.side s.1 s.2.2) = (s.1, s.2.2) then (1 : ℤˣ) else -1)
      rw [← h1]
      rcases T.side_le_two (σ (T.side s.1 s.2.2)) (s.1, s.2.2) (s'.1, s'.2.1) (hσ _) h1 with
        h | h | h
      · rw [if_pos h, if_neg (h ▸ h2)]
      · exact absurd h h2
      · rw [if_pos h, if_neg (h ▸ h2.symm), neg_neg]
  exact key l h.1

end RouteSanity

end TriangulatedPath

end Published2
