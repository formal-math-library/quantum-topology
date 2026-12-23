import Canon.Skein.Teichmuller.Bonahon.Triangulation

noncomputable section

open Set unitInterval CombinatorialTriangulation

namespace TriangulationWideningStar

/-- The boundary of the tetrahedron: faces `(1,2,3), (0,3,2), (0,1,3), (0,2,1)` (face `f` omits
vertex `f`), edges `{0,1}, {0,2}, {0,3}, {1,2}, {1,3}, {2,3} = 0, …, 5`. -/
abbrev tetra : CombinatorialTriangulation where
  Edge := Fin 6
  Face := Fin 4
  side := ![![3, 5, 4], ![2, 5, 1], ![0, 4, 2], ![1, 3, 0]]
  card_side e := by
    rw [Nat.card_eq_fintype_card]
    revert e
    decide

/-- The gluing relation of the closed faces of `Δ`. -/
def closedRel (Δ : CombinatorialTriangulation) (x y : Σ _ : Δ.Face, stdSimplex ℝ (Fin 3)) : Prop :=
  ∃ f g i j t, (f, i) ≠ (g, j) ∧ Δ.side f i = Δ.side g j ∧ x.1 = f ∧ x.2 = triangleEdge i t ∧
    y.1 = g ∧ y.2 = triangleEdge j (σ t)

/-- The closed faces of `Δ` glued: a realization of every `Δ`. -/
def closedRealization (Δ : CombinatorialTriangulation) : Δ.Realization (Quot (closedRel Δ)) where
  toFun := ⟨Quot.mk _, continuous_quot_mk⟩
  isQuotientMap := isQuotientMap_quot_mk
  apply_eq_iff _ _ := ⟨Quot.eqvGen_exact, Quot.eqvGen_sound⟩

/-- The triangulated sphere `∂Δ³`: the four closed faces of `tetra` glued along their six edges. -/
def tetraTriangulation : ClosedSurfaceTriangulation (Quot (closedRel tetra)) where
  comb := tetra
  realization := closedRealization tetra
  isInteriorEdge e := by
    unfold IsInteriorEdge
    rw [Nat.card_eq_fintype_card]
    revert e
    decide
  side_injective f := by
    revert f
    decide

/-- The barycentre of `Δ²`. -/
def bary : stdSimplex ℝ (Fin 3) :=
  ⟨![1 / 3, 1 / 3, 1 / 3], fun i => by fin_cases i <;> norm_num, by
    simp [Fin.sum_univ_three]; norm_num⟩

/-- The point `e_{i+1}(t)` of `Δ²` in coordinates. -/
theorem triangleEdge_apply (i : Fin 3) (t : I) : ((triangleEdge i t).1 : Fin 3 → ℝ) =
    (1 - (t : ℝ)) • (Pi.single i 1 : Fin 3 → ℝ) + (t : ℝ) • (Pi.single (i + 1) 1 : Fin 3 → ℝ) :=
  rfl

/-- The side `i` of `Δ²` misses the vertex `i + 2`. -/
theorem triangleEdge_two (i : Fin 3) (t : I) : (triangleEdge i t).1 (i + 2) = 0 := by
  rw [triangleEdge_apply]; fin_cases i <;> simp

/-- A point in relation to nothing that meets `P` is alone in its class. -/
theorem eqvGen_eq {α : Type*} {r : α → α → Prop} (P : α → Prop) (h : ∀ x y, r x y → ¬P x ∧ ¬P y)
    {x y : α} (hxy : Relation.EqvGen r x y) (hx : P x ∨ P y) : x = y := by
  induction hxy with
  | rel x y hr => exact (hx.elim (h x y hr).1 (h x y hr).2).elim
  | refl => rfl
  | symm x y _ ih => exact (ih hx.symm).symm
  | trans x y z _ _ ih₁ ih₂ =>
    rcases hx with hx | hz
    · obtain rfl := ih₁ (Or.inl hx); exact ih₂ (Or.inl hx)
    · obtain rfl := ih₂ (Or.inr hz); exact ih₁ (Or.inr hz)

/-- An interior point of a face is glued to nothing else. -/
theorem interior_eq {X : Type*} [TopologicalSpace X] {Δ : CombinatorialTriangulation}
    (R : Δ.Realization X) (x y : Σ _ : Δ.Face, stdSimplex ℝ (Fin 3)) (hx : ∀ k, x.2.1 k ≠ 0)
    (h : R.toFun x = R.toFun y) : x = y :=
  eqvGen_eq (fun x : Σ _ : Δ.Face, stdSimplex ℝ (Fin 3) => ∀ k, x.2.1 k ≠ 0)
    (by rintro x y ⟨f, g, i, j, t, -, -, -, hx, -, hy⟩
        exact ⟨fun h => h (i + 2) (by rw [hx, triangleEdge_two]),
          fun h => h (j + 2) (by rw [hy, triangleEdge_two])⟩)
    ((R.apply_eq_iff x y).1 h) (Or.inl hx)

/-- The coordinates of the barycentre are non-zero. -/
theorem bary_ne_zero (k : Fin 3) : bary.1 k ≠ 0 := by
  fin_cases k <;> norm_num [bary]

/-- On `∂Δ³` the star of the barycentre `v` of the face `0` is the face `0`: the one face that
contains `v`.
Catalogue: qt-def-star-of-a-vertex. -/
theorem star_bary :
    tetraTriangulation.star (tetraTriangulation.realization.toFun ⟨(0 : Fin 4), bary⟩) =
      range fun x => tetraTriangulation.realization.toFun ⟨(0 : Fin 4), x⟩ := by
  apply Subset.antisymm
  · refine iUnion₂_subset fun f hf => ?_
    obtain ⟨x, hx⟩ := hf
    obtain rfl : (0 : Fin 4) = f :=
      congrArg Sigma.fst (interior_eq _ ⟨(0 : Fin 4), bary⟩ ⟨f, x⟩ bary_ne_zero hx.symm)
    exact Subset.rfl
  · rintro _ ⟨z, rfl⟩
    exact mem_iUnion₂.2 ⟨(0 : Fin 4), ⟨bary, rfl⟩, z, rfl⟩

/-- The dropped assumption fails at the same point: the barycentre of the face `0` is not a vertex
of `∂Δ³` (it lies outside `V_λ`).
Catalogue: qt-def-star-of-a-vertex. -/
theorem bary_not_mem_vertexSet :
    tetraTriangulation.realization.toFun ⟨(0 : Fin 4), bary⟩ ∉ tetraTriangulation.vertexSet := by
  rintro ⟨y, ⟨k, hk⟩, h⟩
  have := interior_eq tetraTriangulation.realization _ _ bary_ne_zero h.symm
  subst this
  fin_cases k <;> norm_num [bary] at hk

end TriangulationWideningStar
