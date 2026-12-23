import Canon.Surface.Triangulable
import Canon.Surface.IdealTriangulation.Sanity
import Canon.Lemmas.Surface.PuncturedTorusTriangulation

/-!
# Tests for triangulable surfaces

A space is triangulable exactly when it has an ideal triangulation in which every side is glued
to exactly one other side. Triangulability is invariant under homeomorphisms. A non-empty
triangulable space is not compact and has negative Euler characteristic `χ`, and each of its
ideal triangulations without boundary edges has `-2 χ` triangles and `-3 χ` edges.

The torus `Circle × Circle` without its point `(1, 1)` is triangulable: the meridian, the
longitude and the diagonal cut it into two ideal triangles; the torus itself is not. The spaces
glued from two triangles in the pattern of the once-punctured torus and of the thrice-punctured
sphere are triangulable. The sphere, which has no puncture, the plane, which is the
once-punctured sphere, the open annulus, which is the twice-punctured sphere, and the ideal
triangle, whose sides are not glued, are not triangulable.
-/

namespace Surface.IsTriangulable

open AlgebraicTopology

universe u

variable {S : Type u} [TopologicalSpace S]

/-- A space is triangulable exactly when it has an ideal triangulation in which every side of
every triangle is glued to exactly one other side. -/
theorem iff_existsUnique_side :
    IsTriangulable S ↔ ∃ (F E : Type) (T : IdealTriangulation S F E),
      ∀ p : F × Fin 3, ∃! q : F × Fin 3, q ≠ p ∧ T.side q.1 q.2 = T.side p.1 p.2 := by
  constructor
  · rintro ⟨F, E, T, hT⟩
    refine ⟨F, E, T, fun p => ?_⟩
    have h1 : ∃ q : F × Fin 3, q ≠ p ∧ T.side q.1 q.2 = T.side p.1 p.2 := by
      by_contra hne
      refine hT (T.side p.1 p.2) ⟨p, rfl, fun q hq => ?_⟩
      by_contra hqp
      exact hne ⟨q, hqp, hq⟩
    obtain ⟨q, hqp, hq⟩ := h1
    refine ⟨q, ⟨hqp, hq⟩, fun r hr => ?_⟩
    rcases T.side_le_two r p q hr.2 hq.symm with h | h | h
    · exact absurd h hr.1
    · exact absurd h.symm hqp
    · exact h
  · rintro ⟨F, E, T, hT⟩
    refine ⟨F, E, T, fun e he => ?_⟩
    obtain ⟨p, hp, huniq⟩ := he
    obtain ⟨q, ⟨hqp, hq⟩, -⟩ := hT p
    exact hqp (huniq q (hq.trans hp))

/-- A space homeomorphic to a triangulable space is triangulable. -/
theorem of_homeomorph {S' : Type*} [TopologicalSpace S'] (h : IsTriangulable S) (e : S ≃ₜ S') :
    IsTriangulable S' := by
  obtain ⟨F, E, T, hT⟩ := h
  refine ⟨F, E, T.congr e, fun a ha => hT a ?_⟩
  obtain ⟨p, hp, huniq⟩ := ha
  exact ⟨p, hp, huniq⟩

/-- A non-empty triangulable space is not compact: closed surfaces, which have no puncture, are
not triangulable. -/
theorem not_compactSpace [Nonempty S] (h : IsTriangulable S) : ¬ CompactSpace S := by
  obtain ⟨F, E, T, -⟩ := h
  obtain ⟨s⟩ := ‹Nonempty S›
  obtain ⟨f, -, -⟩ := T.exists_faceMap_eq s
  have : Nonempty F := ⟨f⟩
  exact T.not_compactSpace

/-- An ideal triangulation without boundary edges has `-2 χ` triangles and `-3 χ` edges. -/
theorem card_faces_and_card_edges {F E : Type*} (T : IdealTriangulation S F E)
    (hT : ∀ e, ¬ T.IsBoundaryEdge e) :
    (Nat.card F : ℤ) = -2 * eulerCharacteristic S ∧
      (Nat.card E : ℤ) = -3 * eulerCharacteristic S := by
  have : IsEmpty {e : E // T.IsBoundaryEdge e} := ⟨fun e => hT e.1 e.2⟩
  have h0 : Nat.card {e : E // T.IsBoundaryEdge e} = 0 := Nat.card_of_isEmpty
  have h1 := T.card_faces_eq
  have h2 := T.card_edges_eq
  rw [h0] at h1 h2
  constructor
  · simpa using h1
  · simpa using h2

/-- A non-empty triangulable space has negative Euler characteristic. -/
theorem eulerCharacteristic_neg [Nonempty S] (h : IsTriangulable S) :
    eulerCharacteristic S < 0 := by
  obtain ⟨F, E, T, hT⟩ := h
  obtain ⟨s⟩ := ‹Nonempty S›
  obtain ⟨f, -, -⟩ := T.exists_faceMap_eq s
  have := T.finite_faces
  have : Nonempty F := ⟨f⟩
  have h0 : 0 < Nat.card F := Nat.card_pos
  have h1 := (card_faces_and_card_edges T hT).1
  omega

/-- The once-punctured torus, the torus `Circle × Circle` without its point `(1, 1)`, is
triangulable: what is left of the meridian `Circle × {1}`, of the longitude `{1} × Circle` and of
the diagonal cuts it into two ideal triangles, and each of the three arcs is a side of both. -/
theorem puncturedTorus : IsTriangulable ({x | x ≠ 1} : Set (Circle × Circle)) :=
  ⟨Fin 2, Fin 3, IdealTriangulation.puncturedTorus,
    IdealTriangulation.not_puncturedTorus_isBoundaryEdge⟩

/-- The Euler characteristic of the torus without a point is `-1`: every ideal triangulation
of it without boundary edges has two triangles and three edges. -/
theorem eulerCharacteristic_puncturedTorus :
    eulerCharacteristic ({x | x ≠ 1} : Set (Circle × Circle)) = -1 := by
  have h := (card_faces_and_card_edges IdealTriangulation.puncturedTorus
    IdealTriangulation.not_puncturedTorus_isBoundaryEdge).1
  have h2 : (Nat.card (Fin 2) : ℤ) = 2 := by simp
  have h3 : (2 : ℤ) = -2 * eulerCharacteristic ({x | x ≠ 1} : Set (Circle × Circle)) :=
    h2.symm.trans h
  omega

/-- The torus with its point `(1, 1)` put back is not triangulable: it is compact. -/
theorem not_torus : ¬ IsTriangulable (Circle × Circle) := fun h =>
  h.not_compactSpace inferInstance

/-- The space glued from two triangles with the sides `0, 1, 2` each glued in pairs, the
pattern of the once-punctured torus, is triangulable. -/
theorem torus :
    IsTriangulable (IdealRealization (![![0, 1, 2], ![0, 1, 2]] : Fin 2 → Fin 3 → Fin 3)) := by
  obtain ⟨-, T, -, hT, -⟩ := IdealTriangulationSanity.torusPattern_boundary_eq_empty
  exact ⟨Fin 2, Fin 3, T, hT⟩

/-- The thrice-punctured sphere, a triangle glued to its mirror image along the three sides, is
triangulable. -/
theorem sphere :
    IsTriangulable (IdealRealization (![![0, 1, 2], ![0, 2, 1]] : Fin 2 → Fin 3 → Fin 3)) := by
  have hle : SideLeTwo (![![0, 1, 2], ![0, 2, 1]] : Fin 2 → Fin 3 → Fin 3) := by
    unfold SideLeTwo
    decide
  have h0 : ∀ e, ∃ k, (![![0, 1, 2], ![0, 2, 1]] : Fin 2 → Fin 3 → Fin 3) 0 k = e := by
    decide
  have h1 : ∀ e, ∃ k, (![![0, 1, 2], ![0, 2, 1]] : Fin 2 → Fin 3 → Fin 3) 1 k = e := by
    decide
  refine ⟨Fin 2, Fin 3, IdealTriangulation.ofSide _ (by decide) hle, ?_⟩
  rintro e ⟨p, -, huniq⟩
  obtain ⟨k, hk⟩ := h0 e
  obtain ⟨l, hl⟩ := h1 e
  have h01 : (0 : Fin 2) = 1 :=
    congrArg Prod.fst ((huniq (0, k) hk).trans (huniq (1, l) hl).symm)
  exact absurd h01 (by decide)

/-- The Euler characteristics of the once-punctured torus and of the thrice-punctured sphere
are `-1`: two triangles and three edges. -/
theorem eulerCharacteristic_sphere :
    eulerCharacteristic (IdealRealization (![![0, 1, 2], ![0, 2, 1]] : Fin 2 → Fin 3 → Fin 3))
      = -1 := by
  have hle : SideLeTwo (![![0, 1, 2], ![0, 2, 1]] : Fin 2 → Fin 3 → Fin 3) := by
    unfold SideLeTwo
    decide
  rw [(IdealTriangulation.ofSide _ (by decide) hle).eulerCharacteristic_eq]
  simp

/-- The empty space is triangulable, by the empty family of triangles. -/
theorem empty : IsTriangulable Empty := by
  have h : IsEmpty (IdealRealization (fun (f : Empty) (_ : Fin 3) => f)) :=
    ⟨fun z => Quot.ind (β := fun _ => False) (fun p => p.1.elim) z⟩
  exact ⟨Empty, Empty, ⟨fun f _ => f, inferInstance, fun e => e.elim, fun p => p.1.elim,
    Homeomorph.empty⟩, fun e => e.elim⟩

/-- The sphere, a closed surface, is not triangulable. -/
theorem not_sphere_two : ¬ IsTriangulable (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  intro h
  have : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  exact h.not_compactSpace inferInstance

/-- The plane, which is the once-punctured sphere, is not triangulable. -/
theorem not_plane : ¬ IsTriangulable (EuclideanSpace ℝ (Fin 2)) := by
  intro h
  have h1 := h.eulerCharacteristic_neg
  rw [EulerCharacteristicSanity.eulerCharacteristic_euclideanSpace] at h1
  exact absurd h1 (by norm_num)

/-- The open annulus, which is the twice-punctured sphere, is not triangulable. -/
theorem not_annulus : ¬ IsTriangulable (Circle × ℝ) := by
  intro h
  have h1 := h.eulerCharacteristic_neg
  rw [EulerCharacteristicSanity.eulerCharacteristic_prod_of_contractibleSpace,
    EulerCharacteristicSanity.eulerCharacteristic_circle] at h1
  exact absurd h1 (by norm_num)

/-- The ideal triangle, whose three sides are not glued, is not triangulable. -/
theorem not_triangle :
    ¬ IsTriangulable (IdealRealization (fun (_ : Unit) (k : Fin 3) => k)) := by
  intro h
  have : Nonempty (IdealRealization (fun (_ : Unit) (k : Fin 3) => k)) :=
    ⟨IdealRealization.mk _ () ⟨_, IdealTriangulationSanity.barycentre_mem⟩⟩
  have h1 := h.eulerCharacteristic_neg
  have hle : SideLeTwo (fun (_ : Unit) (k : Fin 3) => k) := fun p q r hpq _ =>
    Or.inl (Prod.ext rfl hpq)
  rw [(IdealTriangulation.ofSide (fun (_ : Unit) (k : Fin 3) => k) (fun e => ⟨(), e, rfl⟩)
    hle).eulerCharacteristic_eq] at h1
  simp at h1

/-- The square cut by a diagonal, two triangles with one pair of glued sides, is not
triangulable: four of its sides are not glued. -/
theorem not_square :
    ¬ IsTriangulable (IdealRealization (![![0, 1, 2], ![0, 3, 4]] : Fin 2 → Fin 3 → Fin 5)) := by
  intro h
  have : Nonempty (IdealRealization (![![0, 1, 2], ![0, 3, 4]] : Fin 2 → Fin 3 → Fin 5)) :=
    ⟨IdealRealization.mk _ 0 ⟨_, IdealTriangulationSanity.barycentre_mem⟩⟩
  have h1 := h.eulerCharacteristic_neg
  have hle : SideLeTwo (![![0, 1, 2], ![0, 3, 4]] : Fin 2 → Fin 3 → Fin 5) := by
    unfold SideLeTwo
    decide
  rw [(IdealTriangulation.ofSide (![![0, 1, 2], ![0, 3, 4]] : Fin 2 → Fin 3 → Fin 5) (by decide)
    hle).eulerCharacteristic_eq] at h1
  simp at h1

end Surface.IsTriangulable
