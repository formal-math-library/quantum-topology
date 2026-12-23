/-
Tests for orthogonal representations of plane graphs.
-/
import Canon.CombinatorialMap.Basic.Sanity
import Canon.Lemmas.CombinatorialMap.SmallMaps
import Canon.Published3.CombinatorialMap.OrthogonalRepresentation

/-!
# Tests for orthogonal representations

The theta graph has an orthogonal drawing in which two of its edges have two bends, and none without
bends; a single edge may turn both ways. In general a vertex has at most four edges, and a bounded
face with fewer than four sides has a bend. If every boundary of a face makes four quarter turns, to
the left or to the right, then by Euler's formula exactly one face is an unbounded one.
-/

namespace Published3

namespace OrthogonalRepresentationSanity

open CombinatorialMapB

/-- The angles in the drawing of the theta graph with the vertices `(0, 0)` and `(2, 0)`, a straight
edge between them, and two edges that run around the points `(1, 1)` and `(1, -1)`. -/
def thetaAngle : Fin 6 → ℕ := ![1, 2, 1, 1, 1, 2]

/-- The bends of that drawing.  The edge above leaves the left vertex upwards and turns twice to the
right, the one below leaves it downwards and turns twice to the left. -/
def thetaBends : Fin 6 → List Bool :=
  ![[], [true, true], [false, false], [], [false, false], [true, true]]

/-- The theta graph lies on the sphere. -/
theorem thetaSphere_hasGenus : thetaSphere.HasGenus 0 :=
  ⟨⟨0⟩, thetaSphere_connected, by simp⟩

/-- Example. The theta graph with two edges that have two bends each. -/
theorem thetaDrawing : IsOrthogonalRepresentation thetaSphere 1 thetaAngle thetaBends where
  hasGenus_zero := thetaSphere_hasGenus
  angle_pos := by decide
  sum_angle := by decide
  bends_flip := by decide
  faceTurn_eq := by decide

/-- Example. A single edge that turns to the left twice and then to the right.  Around either of its
ends the only face, which is unbounded, has an angle of four right angles. -/
theorem segmentDrawing : IsOrthogonalRepresentation segmentSphere 0 ![4, 4]
    ![[false, false, true], [false, true, true]] where
  hasGenus_zero := ⟨⟨0⟩, connected_of_parent segmentSphere 0 ![0, 0] ![0, 1] (by decide), by simp⟩
  angle_pos := by decide
  sum_angle := by decide
  bends_flip := by decide
  faceTurn_eq := by decide

/-- Non-example. In the drawing of the theta graph the face above the straight edge is not the
unbounded one. -/
theorem not_thetaDrawing : ¬ IsOrthogonalRepresentation thetaSphere 0 thetaAngle thetaBends := fun h =>
  absurd (h.faceTurn_eq 0) (by decide)

/-- Non-example. At the ends of a single straight edge the angles are full turns; they cannot be
three and five right angles. -/
theorem not_segmentDrawing :
    ¬ IsOrthogonalRepresentation segmentSphere 0 ![3, 5] fun _ => [] := fun h =>
  absurd (h.sum_angle 0) (by decide)

variable {D V E F : Type*} [Fintype D] [DecidableEq V] [DecidableEq F]
  {M : CombinatorialMapB D V E F} {outer : F} {angle : D → ℕ} {bends : D → List Bool}

/-- Property. At most four edges meet at a vertex. -/
theorem card_darts_at_vertex_le (h : IsOrthogonalRepresentation M outer angle bends) (v : V) :
    (Finset.univ.filter fun d => M.vert d = v).card ≤ 4 := by
  rw [← h.sum_angle v, Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun d _ => h.angle_pos d

/-- Property. A bounded face with fewer than four sides has a side with a bend. -/
theorem exists_bend (h : IsOrthogonalRepresentation M outer angle bends) {f : F} (hf : f ≠ outer)
    (h4 : (Finset.univ.filter fun d => M.face d = f).card < 4) :
    ∃ d, M.face d = f ∧ bends d ≠ [] := by
  by_contra! hb
  have h1 := h.faceTurn_eq f
  rw [if_neg hf, faceTurn] at h1
  have h2 : ∀ d ∈ Finset.univ.filter (fun d => M.face d = f),
      (2 - (angle d : ℤ) + (bends d).count false - (bends d).count true) ≤ 1 := by
    intro d hd
    rw [hb d (Finset.mem_filter.1 hd).2]
    have := h.angle_pos d
    simp only [List.count_nil]
    omega
  have h3 := Finset.sum_le_card_nsmul _ _ _ h2
  rw [h1, nsmul_eq_mul, mul_one] at h3
  omega

/-- Non-example. The theta graph has no orthogonal drawing with straight edges. -/
theorem not_theta_straight (outer : Fin 3) (angle : Fin 6 → ℕ) :
    ¬ IsOrthogonalRepresentation thetaSphere outer angle fun _ => [] := by
  intro h
  have key : ∀ o : Fin 3, ∃ f, f ≠ o ∧
      (Finset.univ.filter fun d => thetaSphere.face d = f).card < 4 := by decide
  obtain ⟨f, hf, h4⟩ := key outer
  obtain ⟨d, -, hd⟩ := exists_bend h hf h4
  exact hd rfl

/-- Value. The boundaries of all faces together make `2 * d - 4 * v` quarter turns to the left, for
`d` darts and `v` vertices. -/
theorem sum_faceTurn [Fintype V] [Fintype F]
    (hv : ∀ v, ∑ d with M.vert d = v, angle d = 4)
    (hb : ∀ d, bends (M.flip d) = (bends d).reverse.map not) :
    ∑ f, faceTurn M angle bends f = 2 * (Fintype.card D : ℤ) - 4 * Fintype.card V := by
  have h1 : ∑ d, ((bends d).count false - (bends d).count true : ℤ) = 0 := by
    have h2 : ∑ d, ((bends d).count false - (bends d).count true : ℤ) =
        ∑ d, ((bends d).count true - (bends d).count false : ℤ) := by
      refine (Equiv.sum_comp M.flip _).symm.trans (Finset.sum_congr rfl fun d _ => ?_)
      have h3 : ∀ l : List Bool, (l.map not).count false = l.count true ∧
          (l.map not).count true = l.count false := by
        intro l
        induction l with
        | nil => simp
        | cons a l ih => cases a <;> simp [ih.1, ih.2]
      rw [hb, (h3 _).1, (h3 _).2, List.count_reverse, List.count_reverse]
    have h3 : ∑ d, ((bends d).count true - (bends d).count false : ℤ) =
        -∑ d, ((bends d).count false - (bends d).count true : ℤ) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun d _ => (neg_sub _ _).symm
    rw [h3] at h2
    omega
  have h2 : ∑ d, (angle d : ℤ) = 4 * Fintype.card V := by
    rw [← Finset.sum_fiberwise Finset.univ M.vert]
    have : ∀ v, ∑ d with M.vert d = v, (angle d : ℤ) = 4 := fun v => by
      exact_mod_cast hv v
    simp [this, mul_comm]
  unfold faceTurn
  rw [Finset.sum_fiberwise Finset.univ M.face]
  have h3 : ∀ d, (2 - (angle d : ℤ) + (bends d).count false - (bends d).count true) =
      2 - (angle d : ℤ) + ((bends d).count false - (bends d).count true : ℤ) := fun d => by ring
  rw [Finset.sum_congr rfl fun d _ => h3 d, Finset.sum_add_distrib, Finset.sum_sub_distrib, h1, h2]
  simp [mul_comm]

/-- Property. If the angles are positive and add up to a full turn at every vertex, and the boundary
of every face of a graph on the sphere makes four quarter turns, to the left or to the right, then
exactly one face can be taken as the unbounded one. -/
theorem existsUnique_outer [Fintype V] [Fintype E] [Fintype F] (h0 : M.HasGenus 0)
    (ha : ∀ d, 0 < angle d) (hv : ∀ v, ∑ d with M.vert d = v, angle d = 4)
    (hb : ∀ d, bends (M.flip d) = (bends d).reverse.map not)
    (hf : ∀ f, faceTurn M angle bends f = 4 ∨ faceTurn M angle bends f = -4) :
    ∃! outer, IsOrthogonalRepresentation M outer angle bends := by
  have h1 := sum_faceTurn (M := M) hv hb
  have hE := BasicTest.card_darts_eq_two_mul_card_edges M
  have h2 := h0.2.2
  simp only [Nat.card_eq_fintype_card] at hE h2
  have h3 : ∀ f, faceTurn M angle bends f =
      4 - 8 * if faceTurn M angle bends f = -4 then 1 else 0 := by
    intro f
    rcases hf f with h | h <;> simp [h]
  rw [Finset.sum_congr rfl fun f _ => h3 f, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_boole] at h1
  have h4 : (Finset.univ.filter fun f => faceTurn M angle bends f = -4).card = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
    push_cast at h1 h2
    omega
  obtain ⟨f, h⟩ := Finset.card_eq_one.1 h4
  have h5 : ∀ g, faceTurn M angle bends g = -4 ↔ g = f := fun g => by
    have := congrArg (g ∈ ·) h
    simpa using this
  refine ⟨f, ⟨h0, ha, hv, hb, fun g => ?_⟩, fun g hg => (h5 g).1 (by simpa using hg.faceTurn_eq g)⟩
  split_ifs with hg
  · exact (h5 g).2 hg
  · exact (hf g).resolve_right fun h => hg ((h5 g).1 h)

end OrthogonalRepresentationSanity

end Published3
