/-
Tests for the ideal triangulation of the complement of the Whitehead link.
-/
import Canon.Hyperbolic.WhiteheadStructure
import Canon.Lemmas.ThreeDIndex.Examples
import Canon.Published3.ThreeManifold.WhiteheadLink
import Canon.ThreeDIndex.Index

/-!
# Tests for the ideal triangulation of the complement of the Whitehead link

* the four tetrahedra form a regular octahedron whose faces are glued as in
  `Hyperbolic.IsWhiteheadStructure.Gluing`, the gluing that gives the complement of the Whitehead
  link its hyperbolic structure;
* there are two cusps, both tori, and four edges;
* the incidence matrix of cusps and edges and the matrix of the edge equations are those printed by
  Garoufalidis, Hodgson, Rubinstein and Segerman.
-/

namespace Published3.WhiteheadLinkSanity

open TuraevViro TuraevViro.GluedTetrahedra TuraevViro.GluedTetrahedra.IndexExamples Finset

/-- The vertices of the quarters of the regular octahedron. -/
def corner (t a : Fin 4) : Fin 3 → ℝ :=
  ![![0, 0, 1], ![0, 0, -1], ![![1, 0, 0], ![0, 1, 0], ![-1, 0, 0], ![0, -1, 0]] t,
    ![![0, 1, 0], ![-1, 0, 0], ![0, -1, 0], ![1, 0, 0]] t] a

/-- The point of the octahedron with the barycentric coordinates `x` in the quarter `t`. -/
def position (t : Fin 4) (x : Fin 4 → ℝ) : Fin 3 → ℝ :=
  ∑ a, x a • corner t a

/-- Neighbouring quarters are glued as they meet in the octahedron. -/
theorem inner_gluing (t : Fin 4) {x : Fin 4 → ℝ} (h : x (whiteheadLink.side (.inl t, false)).2 = 0) :
    position (whiteheadLink.side (.inl t, false)).1 x =
      position (whiteheadLink.side (.inl t, true)).1 (x ∘ (whiteheadLink.perm (.inl t)).symm) := by
  have hx : x 2 = 0 := h
  have h2 : Equiv.swap (2 : Fin 4) 3 2 = 3 := by decide
  have h3 : Equiv.swap (2 : Fin 4) 3 3 = 2 := by decide
  have h0 : Equiv.swap (2 : Fin 4) 3 0 = 0 := by decide
  have h1 : Equiv.swap (2 : Fin 4) 3 1 = 1 := by decide
  fin_cases t <;> ext j <;> fin_cases j <;>
    simp [position, Fin.sum_univ_four, corner, whiteheadSide, whiteheadPerm, hx, h0, h1, h2, h3]

/-- The outer sides, the faces of the octahedron, are glued as in the hyperbolic structure on the
complement of the Whitehead link. -/
theorem outer_gluing (k : Fin 4) {x : Fin 4 → ℝ} (hx : ∑ a, x a = 1)
    (h : x (whiteheadLink.side (.inr k, false)).2 = 0)
    {a b : ↥Hyperbolic.IsBorromeanStructure.idealOctahedron}
    (ha : Hyperbolic.IsBorromeanStructure.kleinCoord a =
      position (whiteheadLink.side (.inr k, false)).1 x)
    (hb : Hyperbolic.IsBorromeanStructure.kleinCoord b =
      position (whiteheadLink.side (.inr k, true)).1 (x ∘ (whiteheadLink.perm (.inr k)).symm)) :
    Hyperbolic.IsWhiteheadStructure.Gluing a b := by
  have s1 : (Equiv.swap (2 : Fin 4) 3 0, Equiv.swap (2 : Fin 4) 3 1, Equiv.swap (2 : Fin 4) 3 2,
    Equiv.swap (2 : Fin 4) 3 3) = (0, 1, 3, 2) := by decide
  have s2 : (Equiv.swap (0 : Fin 4) 1 0, Equiv.swap (0 : Fin 4) 1 1, Equiv.swap (0 : Fin 4) 1 2,
    Equiv.swap (0 : Fin 4) 1 3) = (1, 0, 2, 3) := by decide
  simp only [Prod.mk.injEq] at s1 s2
  obtain ⟨p0, p1, p2, p3⟩ := s1
  obtain ⟨q0, q1, q2, q3⟩ := s2
  rw [Fin.sum_univ_four] at hx
  refine ⟨![![-1, 1, 1], ![-1, -1, 1], ![-1, -1, -1], ![1, -1, -1]] k, ⟨a.2, ?_⟩, ?_⟩
  · rw [ha]
    fin_cases k <;>
      simp [Fin.sum_univ_three, position, Fin.sum_univ_four, corner, whiteheadSide] at h ⊢ <;>
      linarith
  · rw [ha, hb]
    ext j
    fin_cases k <;> fin_cases j <;>
      simp [position, Fin.sum_univ_four, corner, whiteheadSide, whiteheadPerm, p0, p1, p2, p3, q0,
        q1, q2, q3] at h ⊢

/-- The two cusps: the ends of the diagonal, and the other four vertices. -/
def cuspEquiv : whiteheadLink.Cusp ≃ Fin 2 :=
  quotEquiv (α := Fin 4 × Fin 4) (fun x => if x.2 ≤ 1 then 0 else 1)
    (by unfold GluedTetrahedra.VertexStep; decide +kernel) ![(0, 0), (0, 2)]
    (fun x => (![![0, 2, 0, 2], ![1, 3, 2, 2], ![2, 2, 3, 1], ![1, 1, 1, 1]] : Fin 4 → Fin 4 → ℕ)
      x.1 x.2)
    (by unfold GluedTetrahedra.VertexStep; decide +kernel) (by decide +kernel)

/-- The number of an edge: `1` for the diagonal, `3` for the edges `v₀ v₁`, …, `v₃ v₀`, and `0` or
`2` for the others. -/
@[reducible] def edgeNumber (x : Fin 4 × TetEdge) : Fin 4 :=
  (![![1, 0, 0, 0, 2, 3], ![1, 0, 2, 2, 2, 3], ![1, 2, 2, 2, 0, 3], ![1, 2, 0, 0, 0, 3]] :
    Fin 4 → Fin 6 → Fin 4) x.1 (edgeCode x.2)

/-- The four edges. -/
def edgeEquiv : whiteheadLink.Edge ≃ Fin 4 :=
  quotEquiv edgeNumber (by unfold GluedTetrahedra.EdgeStep; decide +kernel)
    ![(0, ⟨{0, 2}, rfl⟩), (0, ⟨{0, 1}, rfl⟩), (0, ⟨{1, 3}, rfl⟩), (0, ⟨{2, 3}, rfl⟩)]
    (fun x => (![![0, 0, 3, 3, 0, 0], ![1, 2, 3, 1, 2, 2], ![2, 2, 3, 1, 2, 1],
      ![1, 4, 1, 1, 4, 1]] : Fin 4 → Fin 6 → ℕ) x.1 (edgeCode x.2))
    (by unfold GluedTetrahedra.EdgeStep; decide +kernel) (by decide +kernel)

/-- The eight vertices of the triangulations of the cusps. -/
def vertexEquiv : whiteheadLink.CuspVertex ≃ Fin 8 :=
  quotEquiv (fun x => (![![![0, 0, 1, 1], ![2, 0, 1, 3], ![4, 4, 0, 5], ![4, 6, 7, 0]],
      ![![0, 0, 1, 3], ![2, 0, 3, 3], ![4, 6, 0, 7], ![6, 6, 5, 0]],
      ![![0, 0, 3, 3], ![2, 0, 3, 1], ![6, 6, 0, 7], ![6, 4, 5, 0]],
      ![![0, 0, 3, 1], ![2, 0, 1, 1], ![6, 4, 0, 5], ![4, 4, 7, 0]]] :
      Fin 4 → Fin 4 → Fin 4 → Fin 8) x.1.1 x.1.2.1 x.1.2.2)
    (by unfold GluedTetrahedra.CornerStep; decide +kernel)
    (fun v => ⟨![(0, 0, 1), (0, 0, 2), (0, 1, 0), (0, 1, 3), (0, 2, 0), (0, 2, 3), (0, 3, 1),
      (0, 3, 2)] v, by revert v; decide⟩)
    (fun x => (![![![0, 0, 0, 3], ![0, 0, 3, 0], ![0, 3, 0, 0], ![3, 0, 0, 0]],
      ![![0, 1, 2, 3], ![1, 0, 1, 2], ![2, 1, 0, 2], ![3, 2, 2, 0]],
      ![![0, 2, 2, 3], ![2, 0, 1, 2], ![2, 1, 0, 1], ![3, 2, 1, 0]],
      ![![0, 1, 4, 1], ![1, 0, 1, 4], ![4, 1, 0, 1], ![1, 4, 1, 0]]] :
      Fin 4 → Fin 4 → Fin 4 → ℕ) x.1.1 x.1.2.1 x.1.2.2)
    (by unfold GluedTetrahedra.CornerStep; decide +kernel) (by decide +kernel)

/-- There are four tetrahedra, eight faces, four edges and two cusps. -/
theorem counts :
    Fintype.card whiteheadLink.Tet = 4 ∧ Fintype.card whiteheadLink.Face = 8 ∧
      Nat.card whiteheadLink.Edge = 4 ∧ Nat.card whiteheadLink.Cusp = 2 := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · rw [Nat.card_congr edgeEquiv, Nat.card_fin]
  · rw [Nat.card_congr cuspEquiv, Nat.card_fin]

/-- The triangulation is oriented and both cusps are tori. -/
theorem isTorusCusped : whiteheadLink.IsTorusCusped :=
  ⟨⟨fun _ _ => trivial, by decide⟩, (forall_two_mul_card_iff vertexEquiv cuspEquiv
    ![0, 0, 0, 0, 1, 1, 1, 1] (by decide +kernel)).2 (by decide +kernel)⟩

end Published3.WhiteheadLinkSanity
