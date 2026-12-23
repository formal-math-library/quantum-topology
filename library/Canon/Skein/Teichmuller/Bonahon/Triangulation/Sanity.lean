import Canon.Skein.Teichmuller.Bonahon.Triangulation
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Algebra.Polynomial

noncomputable section

open Set unitInterval CombinatorialTriangulation

namespace BonahonTriangulationSanity

variable {X : Type*} [TopologicalSpace X]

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

/-- The vertex labels of the faces of `tetra`. -/
def lab : Fin 4 → Fin 3 → Fin 4 := ![![1, 2, 3], ![0, 3, 2], ![0, 1, 3], ![0, 2, 1]]

/-- The once-punctured torus: two faces with sides `0, 1, 2` counter-clockwise. -/
abbrev puncturedTorus : CombinatorialTriangulation where
  Edge := Fin 3
  Face := Fin 2
  side _ i := i
  card_side e := by
    rw [Nat.card_eq_fintype_card]
    revert e
    decide

/-- The gluing relation of closed faces. -/
def closedRel (Δ : CombinatorialTriangulation) (x y : Σ _ : Δ.Face, stdSimplex ℝ (Fin 3)) : Prop :=
  ∃ f g i j t, (f, i) ≠ (g, j) ∧ Δ.side f i = Δ.side g j ∧ x.1 = f ∧ x.2 = triangleEdge i t ∧
    y.1 = g ∧ y.2 = triangleEdge j (σ t)

/-- The closed faces of `Δ` glued. -/
def closedRealization (Δ : CombinatorialTriangulation) : Δ.Realization (Quot (closedRel Δ)) where
  toFun := ⟨Quot.mk _, continuous_quot_mk⟩
  isQuotientMap := isQuotientMap_quot_mk
  apply_eq_iff _ _ := ⟨Quot.eqvGen_exact, Quot.eqvGen_sound⟩

/-- The triangulated sphere `∂Δ³` as a realization: the four closed faces of `tetra` glued along
their six edges. -/
def tetraRealization : tetra.Realization (Quot (closedRel tetra)) := closedRealization tetra

/-- The gluing relation of ideal faces. -/
def idealRel (Δ : CombinatorialTriangulation)
    (x y : Σ _ : Δ.Face, {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1}) : Prop :=
  ∃ f g i j t, (f, i) ≠ (g, j) ∧ Δ.side f i = Δ.side g j ∧ x.1 = f ∧ x.2.1 = triangleEdge i t ∧
    y.1 = g ∧ y.2.1 = triangleEdge j (σ t)

/-- The ideal faces of `Δ` glued. -/
def idealRealization (Δ : CombinatorialTriangulation) :
    Δ.IdealRealization (Quot (idealRel Δ)) where
  toFun := ⟨Quot.mk _, continuous_quot_mk⟩
  isQuotientMap := isQuotientMap_quot_mk
  apply_eq_iff _ _ := ⟨Quot.eqvGen_exact, Quot.eqvGen_sound⟩

/-- The triangulated sphere `∂Δ³`. -/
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

/-- A point `(a, b, c)` of `Δ²`. -/
def spt (a b c : ℝ) (h : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c) (h1 : a + b + c = 1) : stdSimplex ℝ (Fin 3) :=
  ⟨![a, b, c], fun i => by fin_cases i <;> simp [h.1, h.2.1, h.2.2], by
    simp [Fin.sum_univ_three, h1]⟩

/-- A point `(a, b, c)` of the ideal triangle. -/
def ipt (a b c : ℝ) (h : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c) (h1 : a + b + c = 1)
    (h2 : a ≠ 1 ∧ b ≠ 1 ∧ c ≠ 1) : {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1} :=
  ⟨spt a b c h h1, fun j => by fin_cases j <;> simp [spt, h2.1, h2.2.1, h2.2.2]⟩

@[simp] theorem spt_val (a b c : ℝ) (h : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c) (h1 : a + b + c = 1) :
    (spt a b c h h1).1 = ![a, b, c] := rfl

@[simp] theorem ipt_val (a b c : ℝ) (h : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c) (h1 : a + b + c = 1)
    (h2 : a ≠ 1 ∧ b ≠ 1 ∧ c ≠ 1) : (ipt a b c h h1 h2).1.1 = ![a, b, c] := rfl

/-- The barycentre of `Δ²`. -/
def bary : stdSimplex ℝ (Fin 3) := spt (1 / 3) (1 / 3) (1 / 3) (by norm_num) (by norm_num)

/-- The position on `∂Δ³ ⊂ ℝ⁴` of the point `p` of the face `f` of `tetra`. -/
def phi (f : Fin 4) (p : Fin 3 → ℝ) : Fin 4 → ℝ := ∑ k, p k • (Pi.single (lab f k) 1 : Fin 4 → ℝ)

theorem eqvGen_map {α β : Type*} {r : α → α → Prop} (φ : α → β)
    (h : ∀ x y, r x y → φ x = φ y) {x y : α} (hxy : Relation.EqvGen r x y) : φ x = φ y := by
  induction hxy with
  | rel x y hr => exact h x y hr
  | refl => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂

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

theorem triangleEdge_apply (i : Fin 3) (t : I) : ((triangleEdge i t).1 : Fin 3 → ℝ) =
    (1 - (t : ℝ)) • (Pi.single i 1 : Fin 3 → ℝ) + (t : ℝ) • (Pi.single (i + 1) 1 : Fin 3 → ℝ) := rfl

theorem triangleEdge_two (i : Fin 3) (t : I) : (triangleEdge i t).1 (i + 2) = 0 := by
  rw [triangleEdge_apply]; fin_cases i <;> simp

theorem phi_triangleEdge (f : Fin 4) (i : Fin 3) (t : I) :
    phi f (triangleEdge i t).1 = (1 - (t : ℝ)) • (Pi.single (lab f i) 1 : Fin 4 → ℝ) +
      (t : ℝ) • Pi.single (lab f (i + 1)) 1 := by
  ext m
  simp only [phi, triangleEdge_apply, Finset.sum_apply, Pi.smul_apply, Fin.sum_univ_three,
    Pi.add_apply, smul_eq_mul]
  fin_cases i <;> simp [add_comm]

theorem lab_consistent : ∀ f g : Fin 4, ∀ i j : Fin 3, (f, i) ≠ (g, j) →
    tetra.side f i = tetra.side g j → lab f i = lab g (j + 1) ∧ lab f (i + 1) = lab g j := by
  decide

theorem phi_glue (f g : Fin 4) (i j : Fin 3) (t : I) (hne : (f, i) ≠ (g, j))
    (h : tetra.side f i = tetra.side g j) :
    phi f (triangleEdge i t).1 = phi g (triangleEdge j (σ t)).1 := by
  obtain ⟨h₁, h₂⟩ := lab_consistent f g i j hne h
  rw [phi_triangleEdge, phi_triangleEdge, h₁, h₂, coe_symm_eq]
  module

theorem phi_self (g : Fin 4) (p : Fin 3 → ℝ) : phi g p g = 0 := by
  simp only [phi, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [Pi.single_apply, if_neg (by revert g k; decide), mul_zero]

theorem phi_lab (g : Fin 4) (p : Fin 3 → ℝ) (m : Fin 3) : phi g p (lab g m) = p m := by
  simp only [phi, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single m (fun k _ hk => by
    rw [Pi.single_apply, if_neg (by revert g k m; decide), mul_zero]) (by simp)]
  simp

/-- The vertex `v_k` of `Δ²`. -/
def vtx (k : Fin 3) : stdSimplex ℝ (Fin 3) := ⟨Pi.single k 1, single_mem_stdSimplex ℝ k⟩

theorem eq_vtx_of_val_eq_one {x : stdSimplex ℝ (Fin 3)} {k : Fin 3} (h : x.1 k = 1) :
    x = vtx k := by
  obtain ⟨hnn, -⟩ := x.2
  have hs := x.2.2
  apply Subtype.ext; funext j
  by_cases hj : j = k
  · subst hj; simp [vtx, h]
  · rw [show (vtx k).1 j = 0 from Pi.single_eq_of_ne hj 1]
    have hpair : x.1 k + x.1 j ≤ ∑ i, x.1 i := by
      rw [← Finset.sum_pair (Ne.symm hj)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hnn i)
    linarith [hnn j]

theorem triangleEdge_zero (i : Fin 3) : triangleEdge i 0 = vtx i :=
  Subtype.ext (by rw [triangleEdge_apply]; simp [vtx])

theorem triangleEdge_one (i : Fin 3) : triangleEdge i 1 = vtx (i + 1) :=
  Subtype.ext (by rw [triangleEdge_apply]; simp [vtx])

/-- The end `v_{i+1}` of side `i` of `f` is glued to the start `v_j` of side `j` of `g`. -/
theorem glue_vertex {Δ : CombinatorialTriangulation} (R : Δ.Realization X) {f g : Δ.Face}
    {i j : Fin 3} (hne : (f, i) ≠ (g, j)) (hs : Δ.side f i = Δ.side g j) :
    R.toFun ⟨f, vtx (i + 1)⟩ = R.toFun ⟨g, vtx j⟩ :=
  (R.apply_eq_iff _ _).2 (.rel _ _ ⟨f, g, i, j, 1, hne, hs, rfl, (triangleEdge_one i).symm, rfl,
    by rw [symm_one, triangleEdge_zero]⟩)

/-- With no faces the triangulated surface is empty (the gluing map is onto).
Catalogue: qt-def-triangulation. -/
theorem isEmpty_of_isEmpty_face {Δ : CombinatorialTriangulation} [IsEmpty Δ.Face]
    (R : Δ.Realization X) : IsEmpty X :=
  ⟨fun x => by obtain ⟨y, -⟩ := R.isQuotientMap.surjective x; exact isEmptyElim y.1⟩

/-- Every triangulation with the tetrahedral combinatorics is a quotient of `∂Δ³`: points glued by
it have the same position on `∂Δ³` (sides are glued reversing, as the orientation requires).
Catalogue: qt-def-triangulation. -/
theorem tetra_phi_eq (R : tetra.Realization X) (x y : Σ _ : Fin 4, stdSimplex ℝ (Fin 3))
    (h : R.toFun x = R.toFun y) : phi x.1 x.2.1 = phi y.1 y.2.1 :=
  eqvGen_map (fun x : Σ _ : Fin 4, stdSimplex ℝ (Fin 3) => phi x.1 x.2.1)
    (by rintro x y ⟨f, g, i, j, t, hne, hs, rfl, hx, rfl, hy⟩; simp only [hx, hy]
        exact phi_glue _ _ i j t hne hs) ((R.apply_eq_iff x y).1 h)

/-- Vertices are glued through the edges: the vertex `0` of the faces `1 = (0,3,2)` and
`2 = (0,1,3)` of `∂Δ³` is one point.
Catalogue: qt-def-triangulation. -/
theorem tetra_vertex_glued (R : tetra.Realization X) :
    R.toFun ⟨(1 : Fin 4), spt 1 0 0 (by norm_num) (by norm_num)⟩ =
      R.toFun ⟨(2 : Fin 4), spt 1 0 0 (by norm_num) (by norm_num)⟩ :=
  (R.apply_eq_iff _ _).2 (.rel _ _ ⟨(1 : Fin 4), (2 : Fin 4), 0, 2, 0, by decide, by decide, rfl,
    Subtype.ext (by rw [triangleEdge_apply]; funext k; fin_cases k <;> simp), rfl,
    Subtype.ext (by rw [triangleEdge_apply]; funext k; fin_cases k <;> simp)⟩)

/-- One triangle with sides `0, 1, 2`: three boundary edges. -/
abbrev oneTriangle : CombinatorialTriangulation where
  Edge := Fin 3
  Face := Unit
  side _ i := i
  card_side e := by
    rw [Nat.card_eq_fintype_card]
    revert e
    decide

/-- Two faces with sides `0, 0, 1` and `1, 2, 2`: every edge is carried by two sides, but no face
has three distinct edges. -/
abbrev repeatedSide : CombinatorialTriangulation where
  Edge := Fin 3
  Face := Fin 2
  side := ![![0, 0, 1], ![1, 2, 2]]
  card_side e := by
    rw [Nat.card_eq_fintype_card]
    revert e
    decide

/-- A triangulation is of a closed surface: the one triangle with three boundary edges (which
`closedRealization` realises) is not the combinatorics of any `ClosedSurfaceTriangulation`.
Catalogue: qt-def-triangulation. -/
theorem not_exists_comb_eq_oneTriangle :
    ¬∃ L : ClosedSurfaceTriangulation X, L.comb = oneTriangle := by
  rintro ⟨L, hL⟩
  have h := L.isInteriorEdge
  rw [hL] at h
  have h0 := h (0 : Fin 3)
  unfold IsInteriorEdge at h0
  rw [Nat.card_eq_fintype_card] at h0
  revert h0
  decide

/-- The three sides of a face carry three distinct edges: `repeatedSide` has a face whose sides
carry `0, 0, 1` and every edge interior, yet it is not the combinatorics of any
`ClosedSurfaceTriangulation`.
Catalogue: qt-def-triangulation. -/
theorem not_exists_comb_eq_repeatedSide :
    (∀ e, repeatedSide.IsInteriorEdge e) ∧
      ¬∃ L : ClosedSurfaceTriangulation X, L.comb = repeatedSide := by
  refine ⟨fun e => ?_, ?_⟩
  · unfold IsInteriorEdge
    rw [Nat.card_eq_fintype_card]
    revert e
    decide
  · rintro ⟨L, hL⟩
    have h := L.side_injective
    rw [hL] at h
    exact absurd (h (0 : Fin 2) (a₁ := 0) (a₂ := 1) rfl) (by decide)

/-- A bare gluing `Realization` is not yet the source's triangulation: there is one with every edge
interior in which two distinct sides of a face carry the same edge (`repeatedSide`, glued).
Catalogue: qt-def-triangulation. -/
theorem exists_realization_repeated_side :
    ∃ (Δ : CombinatorialTriangulation) (Y : Type) (_ : TopologicalSpace Y) (_ : Δ.Realization Y),
      (∀ e, Δ.IsInteriorEdge e) ∧ ∃ f i j, i ≠ j ∧ Δ.side f i = Δ.side f j :=
  ⟨repeatedSide, _, _, closedRealization repeatedSide,
    (not_exists_comb_eq_repeatedSide (X := Unit)).1, 0, 0, 1, by decide, rfl⟩

theorem interior_eq {Δ : CombinatorialTriangulation} (R : Δ.Realization X)
    (x y : Σ _ : Δ.Face, stdSimplex ℝ (Fin 3)) (hx : ∀ k, x.2.1 k ≠ 0)
    (h : R.toFun x = R.toFun y) : x = y :=
  eqvGen_eq (fun x : Σ _ : Δ.Face, stdSimplex ℝ (Fin 3) => ∀ k, x.2.1 k ≠ 0)
    (by rintro x y ⟨f, g, i, j, t, -, -, -, hx, -, hy⟩
        exact ⟨fun h => h (i + 2) (by rw [hx, triangleEdge_two]),
          fun h => h (j + 2) (by rw [hy, triangleEdge_two])⟩)
    ((R.apply_eq_iff x y).1 h) (Or.inl hx)

/-- The barycentre of every face lies in `S_λ`.
Catalogue: qt-def-punctured-surface. -/
theorem bary_mem_puncturedSurface (L : ClosedSurfaceTriangulation X) (f : L.comb.Face) :
    L.realization.toFun ⟨f, bary⟩ ∈ L.puncturedSurface := by
  rintro ⟨y, ⟨k, hk⟩, h⟩
  have := interior_eq L.realization _ _ (fun k => by fin_cases k <;> norm_num [bary]) h.symm
  subst this
  fin_cases k <;> norm_num [bary] at hk

/-- No vertex lies in `S_λ`.
Catalogue: qt-def-punctured-surface. -/
theorem vertex_not_mem_puncturedSurface (L : ClosedSurfaceTriangulation X) (f : L.comb.Face) :
    L.realization.toFun ⟨f, spt 1 0 0 (by norm_num) (by norm_num)⟩ ∉ L.puncturedSurface :=
  fun h => h ⟨_, ⟨0, by simp⟩, rfl⟩

/-- `V_λ` is finite: it is the image of the finitely many face vertices.
Catalogue: qt-def-punctured-surface. -/
theorem vertexSet_finite (L : ClosedSurfaceTriangulation X) : L.vertexSet.Finite := by
  refine (Set.finite_range fun p : L.comb.Face × Fin 3 =>
    L.realization.toFun ⟨p.1, vtx p.2⟩).subset ?_
  rintro _ ⟨⟨f, x⟩, ⟨k, hk⟩, rfl⟩
  exact ⟨(f, k), by rw [eq_vtx_of_val_eq_one (x := x) hk]⟩

/-- A face through `v` lies in the star of `v`.
Catalogue: qt-def-star-of-a-vertex. -/
theorem face_subset_star (L : ClosedSurfaceTriangulation X) (f : L.comb.Face)
    (x : stdSimplex ℝ (Fin 3)) :
    (range fun y => L.realization.toFun ⟨f, y⟩) ⊆ L.star (L.realization.toFun ⟨f, x⟩) := by
  rintro _ ⟨z, rfl⟩
  simp only [ClosedSurfaceTriangulation.star, mem_iUnion]
  exact ⟨f, ⟨x, rfl⟩, z, rfl⟩

/-- The barycentre of a face `g` is not in the star of the barycentre of another face `f` (only
`f` contains it).
Catalogue: qt-def-star-of-a-vertex. -/
theorem bary_not_mem_star (L : ClosedSurfaceTriangulation X) (f g : L.comb.Face) (hfg : f ≠ g) :
    L.realization.toFun ⟨g, bary⟩ ∉ L.star (L.realization.toFun ⟨f, bary⟩) := by
  have hb : ∀ k, bary.1 k ≠ 0 := fun k => by fin_cases k <;> norm_num [bary]
  simp only [ClosedSurfaceTriangulation.star, mem_iUnion, mem_range]
  rintro ⟨h, ⟨x, hx⟩, y, hy⟩
  have e₁ := congrArg Sigma.fst (interior_eq L.realization _ _ hb hx.symm)
  have e₂ := congrArg Sigma.fst (interior_eq L.realization _ _ hb hy.symm)
  exact hfg (e₁.trans e₂.symm)

/-- On `∂Δ³` the star of the vertex `0` (the vertex `v₀` of the faces `1 = (0,3,2)`, `2 = (0,1,3)`,
`3 = (0,2,1)`, glued through the edges) contains the barycentres of the faces `1`, `2`, `3` and not
that of the face `0 = (1,2,3)`, which omits it.
Catalogue: qt-def-star-of-a-vertex. -/
theorem tetra_star_vertex :
    (∀ g : Fin 4, g ≠ 0 → tetraTriangulation.realization.toFun ⟨g, bary⟩ ∈
      tetraTriangulation.star (tetraTriangulation.realization.toFun ⟨(1 : Fin 4), vtx 0⟩)) ∧
    tetraTriangulation.realization.toFun ⟨(0 : Fin 4), bary⟩ ∉
      tetraTriangulation.star (tetraTriangulation.realization.toFun ⟨(1 : Fin 4), vtx 0⟩) := by
  set R : tetra.Realization (Quot (closedRel tetra)) := tetraTriangulation.realization
  have h2 : R.toFun ⟨(2 : Fin 4), vtx 0⟩ = R.toFun ⟨(1 : Fin 4), vtx 0⟩ :=
    glue_vertex R (f := (2 : Fin 4)) (g := (1 : Fin 4)) (i := 2) (j := 0) (by decide) rfl
  have h3 : R.toFun ⟨(3 : Fin 4), vtx 0⟩ = R.toFun ⟨(1 : Fin 4), vtx 0⟩ :=
    (glue_vertex R (f := (1 : Fin 4)) (g := (3 : Fin 4)) (i := 2) (j := 0) (by decide) rfl).symm
  refine ⟨fun g hg => ?_, ?_⟩
  · have hv : R.toFun ⟨g, vtx 0⟩ = R.toFun ⟨(1 : Fin 4), vtx 0⟩ := by
      fin_cases g
      · exact absurd rfl hg
      · rfl
      · exact h2
      · exact h3
    exact mem_iUnion₂.2 ⟨g, ⟨vtx 0, hv⟩, bary, rfl⟩
  · simp only [ClosedSurfaceTriangulation.star, mem_iUnion, mem_range]
    rintro ⟨f, ⟨x, hx⟩, y, hy⟩
    have hb : ∀ k, bary.1 k ≠ 0 := fun k => by fin_cases k <;> norm_num [bary]
    obtain rfl : (0 : Fin 4) = f :=
      congrArg Sigma.fst (interior_eq R ⟨(0 : Fin 4), bary⟩ ⟨f, y⟩ hb hy.symm)
    have e := congrFun (tetra_phi_eq R _ _ hx) 0
    rw [phi_self] at e
    have e' := phi_lab 1 (vtx 0).1 0
    change phi 1 (vtx 0).1 0 = _ at e'
    rw [e'] at e
    simp [vtx] at e

/-- The closed one-vertex torus: the two closed faces of `puncturedTorus` glued, every edge a loop.
-/
def torusTriangulation : ClosedSurfaceTriangulation (Quot (closedRel puncturedTorus)) where
  comb := puncturedTorus
  realization := closedRealization puncturedTorus
  isInteriorEdge e := by
    unfold IsInteriorEdge
    rw [Nat.card_eq_fintype_card]
    revert e
    decide
  side_injective f := by
    revert f
    decide

theorem phi_vtx (f : Fin 4) (k : Fin 3) : phi f (vtx k).1 = Pi.single (lab f k) 1 := by
  rw [← triangleEdge_zero, phi_triangleEdge]
  simp

/-- Vertices of `∂Δ³` glued by a triangulation carry the same label. -/
theorem tetra_lab_eq {R : tetra.Realization X} {f g : Fin 4} {k l : Fin 3}
    (h : R.toFun ⟨f, vtx k⟩ = R.toFun ⟨g, vtx l⟩) : lab f k = lab g l := by
  have e := congrFun (tetra_phi_eq R _ _ h) (lab f k)
  simp only [phi_vtx, Pi.single_eq_same, Pi.single_apply] at e
  split_ifs at e with hl
  · exact hl
  · exact absurd e one_ne_zero

/-- `∂Δ³` is combinatorial: its six edges join six distinct pairs of its four vertices.
Catalogue: qt-def-combinatorial-triangulation. -/
theorem tetraTriangulation_isCombinatorial : tetraTriangulation.IsCombinatorial := by
  have hne : ∀ (f : Fin 4) (i : Fin 3), lab f i ≠ lab f (i + 1) := by decide
  have hpair : ∀ (f g : Fin 4) (i j : Fin 3),
      (lab f i = lab g j ∧ lab f (i + 1) = lab g (j + 1)) ∨
        (lab f i = lab g (j + 1) ∧ lab f (i + 1) = lab g j) → tetra.side f i = tetra.side g j := by
    decide
  refine ⟨fun f i h => ?_, fun f i g j h => ?_⟩
  · rw [Sym2.mk_isDiag_iff, triangleEdge_zero, triangleEdge_one] at h
    exact hne f i (tetra_lab_eq h)
  · beta_reduce at h
    rw [triangleEdge_zero, triangleEdge_one, triangleEdge_zero, triangleEdge_one, Sym2.eq_iff] at h
    exact hpair f g i j (h.imp (fun h => ⟨tetra_lab_eq h.1, tetra_lab_eq h.2⟩)
      fun h => ⟨tetra_lab_eq h.1, tetra_lab_eq h.2⟩)

/-- The closed one-vertex torus is not combinatorial: both ends of the side `0` of the face `0` are
its one vertex.
Catalogue: qt-def-combinatorial-triangulation. -/
theorem torusTriangulation_not_isCombinatorial : ¬torusTriangulation.IsCombinatorial := by
  rintro ⟨h, -⟩
  have e : ∀ (f g : Fin 2) (i : Fin 3), (f, i) ≠ (g, i) →
      torusTriangulation.realization.toFun ⟨f, vtx (i + 1)⟩ =
        torusTriangulation.realization.toFun ⟨g, vtx i⟩ :=
    fun f g i hne => glue_vertex torusTriangulation.realization (f := f) (g := g) hne rfl
  apply h (0 : Fin 2) 0
  rw [Sym2.mk_isDiag_iff, triangleEdge_zero, triangleEdge_one]
  exact ((((e 1 0 0 (by decide)).symm.trans (e 0 1 1 (by decide)).symm).trans
    (e 1 0 2 (by decide)).symm).trans (e 0 1 0 (by decide)).symm)

/-- Subdividing a face of `∂Δ³` adds three edges: `6 + 3 = 9`.
Catalogue: qt-con-stellar-subdivision-of-a-triangulated-surface. -/
theorem tetra_subdivide_card_edge : Nat.card (tetra.subdivide (0 : Fin 4)).Edge = 9 := by
  show Nat.card (Fin 6 ⊕ Fin 3) = 9
  simp

/-- The new faces `k` and `k + 1` share the new edge from `v₀` to `v_{k+1}`, namely `e'_{n+k+2}`
(opposite the side `k + 2` of `T`).
Catalogue: qt-con-stellar-subdivision-of-a-triangulated-surface. -/
theorem subdivide_side_shared (Δ : CombinatorialTriangulation) (T : Δ.Face) (k : Fin 3) :
    (Δ.subdivide T).side (.inr k) 1 = .inr (k + 2) ∧
      (Δ.subdivide T).side (.inr (k + 1)) 2 = .inr (k + 2) := by
  show Δ.subdivideSide T (.inr k) 1 = _ ∧ Δ.subdivideSide T (.inr (k + 1)) 2 = _
  simp only [subdivideSide, Sum.elim_inr, if_neg (by decide : (1 : Fin 3) ≠ 0),
    if_neg (by decide : (2 : Fin 3) ≠ 0), Sum.inr.injEq]
  revert k
  decide

theorem subdivide_side_inr (Δ : CombinatorialTriangulation) (T : Δ.Face) (k i : Fin 3)
    (hi : i ≠ 0) : (Δ.subdivide T).side (.inr k) i = .inr (k - i) := by
  show Δ.subdivideSide T (.inr k) i = _
  simp only [subdivideSide, Sum.elim_inr, if_neg hi]

/-- For a triangulated surface, the outer side of the new face `k` of a subdivision at `T` is the
side `k` of `T`: `R'(k, e₁(t)) = R(T, e_{k+1}(t))`, through the old face glued to `T` there.
Catalogue: qt-con-stellar-subdivision-of-a-triangulated-surface. -/
theorem isSubdivision_outer_side (L : ClosedSurfaceTriangulation X) {T : L.comb.Face}
    {R' : (L.comb.subdivide T).Realization X} (h : L.realization.IsSubdivision R') (k : Fin 3)
    (t : I) : R'.toFun ⟨.inr k, triangleEdge 0 t⟩ = L.realization.toFun ⟨T, triangleEdge k t⟩ := by
  obtain ⟨p, q, hpq, -⟩ := Nat.card_eq_two_iff.1 (L.isInteriorEdge (L.comb.side T k))
  obtain ⟨⟨⟨g, j⟩, hgj⟩, hne⟩ : ∃ p : {p : L.comb.Face × Fin 3 //
      L.comb.side p.1 p.2 = L.comb.side T k}, p.1 ≠ (T, k) := by
    by_contra hc
    push Not at hc
    exact hpq (Subtype.ext ((hc p).trans (hc q).symm))
  have hg : g ≠ T := by
    rintro rfl
    exact hne (Prod.ext rfl (L.side_injective g hgj))
  have e : R'.toFun ⟨.inr k, triangleEdge 0 t⟩ = R'.toFun ⟨.inl ⟨g, hg⟩, triangleEdge j (σ t)⟩ :=
    (R'.apply_eq_iff _ _).2 (.rel _ _ ⟨.inr k, .inl ⟨g, hg⟩, 0, j, t,
      fun h => Sum.inr_ne_inl (congrArg Prod.fst h), by
        show L.comb.subdivideSide T (.inr k) 0 = L.comb.subdivideSide T (.inl ⟨g, hg⟩) j
        simp only [subdivideSide, Sum.elim_inr, Sum.elim_inl, if_pos, hgj], rfl, rfl, rfl, rfl⟩)
  rw [e, h.1 ⟨g, hg⟩]
  exact (L.realization.apply_eq_iff _ _).2 (.rel _ _ ⟨g, T, j, k, σ t, hne, hgj, rfl, rfl, rfl,
    by rw [symm_symm]⟩)

/-- The outer side of the new face `k` lies on the side `k` of `T` pointwise as soon as that side
is an interior edge and the three sides of `T` are distinct: `R'(k, e₁(t)) = R(T, e_{k+1}(t))`.
Catalogue: qt-con-stellar-subdivision-of-a-triangulated-surface. -/
theorem isSubdivision_outer_side_of {Δ : CombinatorialTriangulation} {T : Δ.Face}
    {R : Δ.Realization X} {R' : (Δ.subdivide T).Realization X} (h : R.IsSubdivision R')
    (hT : Function.Injective (Δ.side T)) (k : Fin 3) (hk : Δ.IsInteriorEdge (Δ.side T k))
    (t : I) : R'.toFun ⟨.inr k, triangleEdge 0 t⟩ = R.toFun ⟨T, triangleEdge k t⟩ := by
  obtain ⟨p, q, hpq, -⟩ := Nat.card_eq_two_iff.1 hk
  obtain ⟨⟨⟨g, j⟩, hgj⟩, hne⟩ : ∃ p : {p : Δ.Face × Fin 3 //
      Δ.side p.1 p.2 = Δ.side T k}, p.1 ≠ (T, k) := by
    by_contra hc
    push Not at hc
    exact hpq (Subtype.ext ((hc p).trans (hc q).symm))
  have hg : g ≠ T := by
    rintro rfl
    exact hne (Prod.ext rfl (hT hgj))
  have e : R'.toFun ⟨.inr k, triangleEdge 0 t⟩ = R'.toFun ⟨.inl ⟨g, hg⟩, triangleEdge j (σ t)⟩ :=
    (R'.apply_eq_iff _ _).2 (.rel _ _ ⟨.inr k, .inl ⟨g, hg⟩, 0, j, t,
      fun h => Sum.inr_ne_inl (congrArg Prod.fst h), by
        show Δ.subdivideSide T (.inr k) 0 = Δ.subdivideSide T (.inl ⟨g, hg⟩) j
        simp only [subdivideSide, Sum.elim_inr, Sum.elim_inl, if_pos, hgj], rfl, rfl, rfl, rfl⟩)
  rw [e, h.1 ⟨g, hg⟩]
  exact (R.apply_eq_iff _ _).2 (.rel _ _ ⟨g, T, j, k, σ t, hne, hgj, rfl, rfl, rfl,
    by rw [symm_symm]⟩)

/-- The points `(k, v₂)` of the new faces (the new vertex `v₀`) are glued only among themselves. -/
theorem newVertex_glue {Δ : CombinatorialTriangulation} {T : Δ.Face}
    {f g : (Δ.subdivide T).Face} {i j : Fin 3} {t : I} (hne : (f, i) ≠ (g, j))
    (hs : (Δ.subdivide T).side f i = (Δ.subdivide T).side g j) (hf : f.isRight)
    (ht : triangleEdge i t = vtx 2) : g.isRight ∧ triangleEdge j (σ t) = vtx 2 := by
  have hv : ∀ m, (triangleEdge i t).1 m = (vtx 2).1 m := fun m => by rw [ht]
  have h2 := triangleEdge_two i t
  rcases f with f | k
  · simp at hf
  have hi : i ≠ 0 := by rintro rfl; rw [hv] at h2; simp [vtx] at h2
  rw [subdivide_side_inr _ _ _ _ hi] at hs
  rcases g with g | l
  · exact absurd hs (by simp [subdivide, subdivideSide])
  have hj : j ≠ 0 := by
    rintro rfl
    exact absurd hs (by simp [subdivide, subdivideSide])
  rw [subdivide_side_inr _ _ _ _ hj] at hs
  replace hs : k - i = l - j := Sum.inr_injective hs
  refine ⟨rfl, ?_⟩
  rcases (by decide : ∀ i : Fin 3, i ≠ 0 → i = 1 ∨ i = 2) i hi with rfl | rfl <;>
    rcases (by decide : ∀ i : Fin 3, i ≠ 0 → i = 1 ∨ i = 2) j hj with rfl | rfl
  · exact absurd (by rw [sub_left_inj] at hs; rw [hs]) hne
  · have := hv 1
    rw [triangleEdge_apply] at this
    simp [vtx] at this
    have ht1 : t = 1 := Subtype.ext (by rw [Set.Icc.coe_one]; linarith)
    rw [ht1, symm_one, triangleEdge_zero]
  · have := hv 0
    rw [triangleEdge_apply] at this
    simp [vtx] at this
    rw [this, symm_zero, triangleEdge_one]
    rfl
  · exact absurd (by rw [sub_left_inj] at hs; rw [hs]) hne

theorem eqvGen_iff {α : Type*} {r : α → α → Prop} (P : α → Prop)
    (h : ∀ x y, r x y → (P x → P y) ∧ (P y → P x)) {x y : α} (hxy : Relation.EqvGen r x y) :
    P x ↔ P y :=
  Iff.of_eq (eqvGen_map P (fun x y hr => propext ⟨(h x y hr).1, (h x y hr).2⟩) hxy)

/-- The common vertex `v₀ = (k, v₂)` of the new faces of a subdivision of a triangulated surface is
not a vertex of `λ`.
Catalogue: qt-con-stellar-subdivision-of-a-triangulated-surface. -/
theorem isSubdivision_newVertex_not_mem (L : ClosedSurfaceTriangulation X) {T : L.comb.Face}
    {R' : (L.comb.subdivide T).Realization X} (h : L.realization.IsSubdivision R') (k : Fin 3) :
    R'.toFun ⟨.inr k, vtx 2⟩ ∉ L.vertexSet := by
  rintro ⟨⟨f, x⟩, ⟨m, hm⟩, hw⟩
  obtain rfl := eq_vtx_of_val_eq_one (x := x) hm
  let P : (Σ _ : (L.comb.subdivide T).Face, stdSimplex ℝ (Fin 3)) → Prop :=
    fun y => y.1.isRight ∧ y.2 = vtx 2
  have hP : ∀ y, R'.toFun y = R'.toFun ⟨.inr k, vtx 2⟩ → P y := fun y hy =>
    (eqvGen_iff P (by
      rintro _ _ ⟨f, g, i, j, t, hne, hs, rfl, hx, rfl, hy⟩
      refine ⟨fun hPx => ?_, fun hPy => ?_⟩
      · have := newVertex_glue hne hs hPx.1 (hx ▸ hPx.2)
        exact ⟨this.1, hy ▸ this.2⟩
      · have := newVertex_glue (t := σ t) (fun e => hne e.symm) hs.symm hPy.1
          (hy ▸ hPy.2)
        rw [symm_symm] at this
        exact ⟨this.1, hx ▸ this.2⟩) ((R'.apply_eq_iff _ _).1 hy)).2 ⟨rfl, rfl⟩
  by_cases hf : f = T
  · subst hf
    have := (hP ⟨.inr m, triangleEdge 0 0⟩ (by
      rw [isSubdivision_outer_side L h, triangleEdge_zero, hw])).2
    rw [triangleEdge_zero] at this
    have := congrFun (congrArg Subtype.val this) 2
    simp [vtx] at this
  · exact absurd (hP ⟨.inl ⟨f, hf⟩, vtx m⟩ (by rw [h.1, hw])).1 (by simp)

/-- The number of corners' classes, through a labelling `ℓ` constant on adjacent corners, with one
representative corner per label to which every corner is adjacent. -/
theorem card_puncture_eq {Δ : CombinatorialTriangulation} {n : ℕ} (ℓ : Δ.Corner → Fin n)
    (rep : Fin n → Δ.Corner) (hresp : ∀ c c', Δ.CornerAdj c c' → ℓ c = ℓ c')
    (hrep : ∀ k, ℓ (rep k) = k) (hconn : ∀ f i, (Quot.mk _ (Δ.sideCorner f i false) :
      Δ.Puncture) = Quot.mk _ (rep (ℓ (Δ.sideCorner f i false)))) :
    Nat.card Δ.Puncture = n := by
  have hc : ∀ c : Δ.Corner, ∃ i, c = Δ.sideCorner c.1 i false := by
    rintro ⟨f, s, hs⟩
    have : ∀ s : Sym2 (Fin 3), ¬ s.IsDiag → ∃ i : Fin 3, s = s(i, i + 1) := by decide
    obtain ⟨i, rfl⟩ := this s hs
    exact ⟨i, rfl⟩
  rw [← Nat.card_fin n]
  refine Nat.card_eq_of_bijective (Quot.lift ℓ hresp) ⟨?_, fun k => ⟨Quot.mk _ (rep k), hrep k⟩⟩
  have key : ∀ c : Δ.Corner, (Quot.mk _ c : Δ.Puncture) = Quot.mk _ (rep (ℓ c)) := fun c => by
    obtain ⟨i, hi⟩ := hc c
    rw [hi]
    exact hconn _ _
  rintro ⟨c⟩ ⟨c'⟩ (h : ℓ c = ℓ c')
  rw [key c, key c', h]

/-- Two sides carrying one edge put the end of the first and the start of the second at one
puncture. -/
theorem puncture_glue {Δ : CombinatorialTriangulation} {f g : Δ.Face} {i j : Fin 3}
    (hne : (f, i) ≠ (g, j)) (hs : Δ.side f i = Δ.side g j) :
    (Quot.mk _ (Δ.sideCorner f i false) : Δ.Puncture) =
      Quot.mk _ (Δ.sideCorner g (j + 2) false) := by
  have e : Δ.sideCorner g j true = Δ.sideCorner g (j + 2) false := by
    have h : j + 2 + 1 = j := by fin_cases j <;> rfl
    refine Prod.ext rfl (Subtype.ext ?_)
    change s(j, j + 2) = s(j + 2, j + 2 + 1)
    rw [h, Sym2.eq_swap]
  rw [← e]
  exact Quot.sound ⟨f, g, i, j, hne, hs, rfl, rfl⟩

/-- The once-punctured torus has one puncture.
Catalogue: qt-con-stellar-subdivision-of-a-triangulated-surface. -/
theorem puncturedTorus_card_puncture : Nat.card puncturedTorus.Puncture = 1 := by
  have L := fun (f g : Fin 2) (i : Fin 3) (hne : (f, i) ≠ (g, i)) =>
    puncture_glue (Δ := puncturedTorus) (f := f) (g := g) (i := i) (j := i) hne rfl
  have e₁ : (Quot.mk _ (puncturedTorus.sideCorner 1 2 false) : puncturedTorus.Puncture) =
      Quot.mk _ (puncturedTorus.sideCorner 0 0 false) := (L 0 1 0 (by decide)).symm
  have e₂ : (Quot.mk _ (puncturedTorus.sideCorner 0 1 false) : puncturedTorus.Puncture) =
      Quot.mk _ (puncturedTorus.sideCorner 1 2 false) := (L 1 0 2 (by decide)).symm
  have e₃ : (Quot.mk _ (puncturedTorus.sideCorner 1 0 false) : puncturedTorus.Puncture) =
      Quot.mk _ (puncturedTorus.sideCorner 0 1 false) := (L 0 1 1 (by decide)).symm
  have e₄ : (Quot.mk _ (puncturedTorus.sideCorner 1 1 false) : puncturedTorus.Puncture) =
      Quot.mk _ (puncturedTorus.sideCorner 0 0 false) := L 1 0 1 (by decide)
  have e₅ : (Quot.mk _ (puncturedTorus.sideCorner 0 2 false) : puncturedTorus.Puncture) =
      Quot.mk _ (puncturedTorus.sideCorner 1 1 false) := L 0 1 2 (by decide)
  refine card_puncture_eq (fun _ => 0) (fun _ => puncturedTorus.sideCorner 0 0 false)
    (fun _ _ _ => rfl) (fun k => Subsingleton.elim _ _) fun f i => ?_
  rcases (by decide : ∀ f : Fin 2, f = 0 ∨ f = 1) f with rfl | rfl <;>
    rcases (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i with rfl | rfl | rfl <;>
    simp only [e₁, e₂, e₃, e₄, e₅]

/-- The once-punctured torus subdivided at its face `0`. -/
abbrev subTorus : CombinatorialTriangulation := puncturedTorus.subdivide 0

/-- The face `1` of the once-punctured torus, an old face of `subTorus`. -/
abbrev subTorusOld : subTorus.Face := .inl ⟨1, by decide⟩

/-- The labelling of the corners of the subdivided once-punctured torus: `1` at the new vertex
(the corners `(k, {1, 2})` at `v₂` of the new faces), `0` at the old puncture. -/
def subdivideLabel (c : (puncturedTorus.subdivide 0).Corner) : Fin 2 :=
  if c.1.isRight ∧ c.2.1 = s(1, 2) then 1 else 0

/-- Subdividing a face of the once-punctured torus adds one puncture, `p_{λ'} = p_λ + 1 = 2`.
Catalogue: qt-con-stellar-subdivision-of-a-triangulated-surface. -/
theorem puncturedTorus_subdivide_card_puncture :
    Nat.card (puncturedTorus.subdivide 0).Puncture = Nat.card puncturedTorus.Puncture + 1 := by
  rw [puncturedTorus_card_puncture]
  have L := fun (f g : subTorus.Face) (i j : Fin 3) (hne : (f, i) ≠ (g, j))
    (hs : subTorus.side f i = subTorus.side g j) => puncture_glue hne hs
  have hAN : ∀ i k j, ((subTorusOld, i) : subTorus.Face × Fin 3) ≠ (.inr k, j) :=
    fun _ _ _ h => Sum.inl_ne_inr (congrArg Prod.fst h)
  have hNA : ∀ i k j, ((.inr k, j) : subTorus.Face × Fin 3) ≠ (subTorusOld, i) :=
    fun _ _ _ h => Sum.inr_ne_inl (congrArg Prod.fst h)
  have hNN : ∀ k l, ((.inr k, 2) : subTorus.Face × Fin 3) ≠ (.inr l, 1) :=
    fun _ _ h => (by decide : (2 : Fin 3) ≠ 1) (congrArg Prod.snd h)
  have hNN' : ∀ k l, ((.inr k, 1) : subTorus.Face × Fin 3) ≠ (.inr l, 2) :=
    fun _ _ h => (by decide : (1 : Fin 3) ≠ 2) (congrArg Prod.snd h)
  have e₁ : (Quot.mk _ (subTorus.sideCorner (.inr 0) 2 false) : subTorus.Puncture) =
      Quot.mk _ (subTorus.sideCorner subTorusOld 0 false) :=
    (L subTorusOld (.inr 0) 0 0 (hAN _ _ _) rfl).symm
  have e₂ : (Quot.mk _ (subTorus.sideCorner (.inr 1) 0 false) : subTorus.Puncture) =
      Quot.mk _ (subTorus.sideCorner subTorusOld 0 false) :=
    L (.inr 1) subTorusOld 0 1 (hNA _ _ _) rfl
  have e₃ : (Quot.mk _ (subTorus.sideCorner (.inr 2) 2 false) : subTorus.Puncture) =
      Quot.mk _ (subTorus.sideCorner (.inr 1) 0 false) := L (.inr 2) (.inr 1) 2 1 (hNN _ _) rfl
  have e₄ : (Quot.mk _ (subTorus.sideCorner subTorusOld 2 false) : subTorus.Puncture) =
      Quot.mk _ (subTorus.sideCorner (.inr 2) 2 false) := L subTorusOld (.inr 2) 2 0 (hAN _ _ _) rfl
  have e₅ : (Quot.mk _ (subTorus.sideCorner (.inr 0) 0 false) : subTorus.Puncture) =
      Quot.mk _ (subTorus.sideCorner subTorusOld 2 false) :=
    L (.inr 0) subTorusOld 0 0 (hNA _ _ _) rfl
  have e₆ : (Quot.mk _ (subTorus.sideCorner (.inr 2) 0 false) : subTorus.Puncture) =
      Quot.mk _ (subTorus.sideCorner (.inr 0) 2 false) :=
    (L (.inr 0) (.inr 2) 2 1 (hNN _ _) rfl).symm
  have e₇ : (Quot.mk _ (subTorus.sideCorner subTorusOld 1 false) : subTorus.Puncture) =
      Quot.mk _ (subTorus.sideCorner (.inr 2) 0 false) :=
    (L (.inr 2) subTorusOld 0 2 (hNA _ _ _) rfl).symm
  have e₈ : (Quot.mk _ (subTorus.sideCorner (.inr 1) 2 false) : subTorus.Puncture) =
      Quot.mk _ (subTorus.sideCorner subTorusOld 1 false) :=
    (L subTorusOld (.inr 1) 1 0 (hAN _ _ _) rfl).symm
  have e₉ : (Quot.mk _ (subTorus.sideCorner (.inr 2) 1 false) : subTorus.Puncture) =
      Quot.mk _ (subTorus.sideCorner (.inr 0) 1 false) := L (.inr 2) (.inr 0) 1 2 (hNN' _ _) rfl
  have e₁₀ : (Quot.mk _ (subTorus.sideCorner (.inr 1) 1 false) : subTorus.Puncture) =
      Quot.mk _ (subTorus.sideCorner (.inr 2) 1 false) := L (.inr 1) (.inr 2) 1 2 (hNN' _ _) rfl
  refine card_puncture_eq subdivideLabel
    ![subTorus.sideCorner subTorusOld 0 false, subTorus.sideCorner (.inr 0) 1 false]
    ?_ (by decide) fun f i => ?_
  · rintro c c' ⟨f, g, i, j, hne, hs, rfl, rfl⟩
    rcases f with ⟨f, hf⟩ | k <;> rcases g with ⟨g, hg⟩ | l
    · replace hne : ¬(f = g ∧ i = j) := fun h => hne (by obtain ⟨rfl, rfl⟩ := h; rfl)
      decide +revert
    · clear hne
      decide +revert
    · clear hne
      decide +revert
    · replace hne : ¬(k = l ∧ i = j) := fun h => hne (by obtain ⟨rfl, rfl⟩ := h; rfl)
      decide +revert
  · rcases f with ⟨f, hf⟩ | k
    · obtain rfl : f = 1 := by decide +revert
      rcases (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i with rfl | rfl | rfl <;>
        (try simp only [e₁, e₂, e₃, e₄, e₆, e₇]) <;> rfl
    · rcases (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) k with rfl | rfl | rfl <;>
        rcases (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i with rfl | rfl | rfl <;>
        (try simp only [e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, e₁₀]) <;> rfl

/-- The barycentre of the ideal triangle. -/
def ibary : {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1} :=
  ipt (1 / 3) (1 / 3) (1 / 3) (by norm_num) (by norm_num) (by norm_num)

theorem tetra_phi_eq_ideal (R : tetra.IdealRealization X)
    (x y : Σ _ : Fin 4, {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1})
    (h : R.toFun x = R.toFun y) : phi x.1 x.2.1.1 = phi y.1 y.2.1.1 :=
  eqvGen_map (fun x : Σ _ : Fin 4, {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1} => phi x.1 x.2.1.1)
    (by rintro x y ⟨f, g, i, j, t, hne, hs, rfl, hx, rfl, hy⟩; simp only [hx, hy]
        exact phi_glue _ _ i j t hne hs) ((R.apply_eq_iff x y).1 h)

/-- The barycentre of every face is a vertex of `Γ` and lies on `Γ`.
Catalogue: qt-con-dual-graph-of-a-triangulation. -/
theorem bary_mem_dualGraph {Δ : CombinatorialTriangulation} (R : Δ.IdealRealization X)
    (f : Δ.Face) : R.toFun ⟨f, ibary⟩ ∈ R.dualGraph ∩ R.dualVertices := by
  have e : ibary.1.1 = fun _ => 1 / 3 := by
    funext k; fin_cases k <;> simp [ibary]
  exact ⟨⟨_, ⟨0, by convert left_mem_segment ℝ _ _ using 1⟩, rfl⟩, ⟨_, e, rfl⟩⟩

/-- On the four-punctured sphere `∂Δ³`, the point `(4/5, 1/10, 1/10)` of a face (near a puncture)
is not on `Γ`: the spokes end at the midpoints of the sides, not at the punctures.
Catalogue: qt-con-dual-graph-of-a-triangulation. -/
theorem tetra_not_mem_dualGraph (R : tetra.IdealRealization X) :
    R.toFun ⟨(0 : Fin 4), ipt (4 / 5) (1 / 10) (1 / 10) (by norm_num) (by norm_num) (by norm_num)⟩ ∉
      R.dualGraph := by
  rintro ⟨⟨g, y⟩, ⟨i, a, b, ha, hb, hab, hy⟩, h⟩
  have e : phi g y.1.1 1 = phi 0 ![4 / 5, 1 / 10, 1 / 10] 1 :=
    congrFun (tetra_phi_eq_ideal R _ _ h) 1
  rw [← hy] at e
  fin_cases g <;> fin_cases i <;>
    simp [phi, lab, Fin.sum_univ_three, Pi.single_apply] at e <;> linarith

/-- The midpoint of side `0` of a face (its switch) lies on the branch of the corner `{0, 1}`.
Catalogue: qt-con-train-track-dual-to-an-ideal-triangulation. -/
theorem switch_mem_trainTrackBranch {Δ : CombinatorialTriangulation} (R : Δ.IdealRealization X)
    (T : Δ.Face) :
    R.toFun ⟨T, ipt (1 / 2) (1 / 2) 0 (by norm_num) (by norm_num) (by norm_num)⟩ ∈
      R.trainTrackBranch (T, ⟨s(0, 1), by decide⟩) :=
  ⟨_, ⟨rfl, by simp [idealTriangleCornerArc, cornerVertex]⟩, rfl⟩

/-- On `∂Δ³` the barycentre of a face is not on `τ_λ`.
Catalogue: qt-con-train-track-dual-to-an-ideal-triangulation. -/
theorem tetra_bary_not_mem_trainTrack (R : tetra.IdealRealization X) :
    R.toFun ⟨(0 : Fin 4), ibary⟩ ∉ R.trainTrack := by
  simp only [IdealRealization.trainTrack, mem_iUnion]
  rintro ⟨c, ⟨g, y⟩, ⟨rfl, hy⟩, h⟩
  have e : phi c.1 y.1.1 (lab c.1 (cornerVertex c.2.1 + 1 + 2)) =
      phi 0 ibary.1.1 (lab c.1 (cornerVertex c.2.1 + 1 + 2)) :=
    congrFun (tetra_phi_eq_ideal R _ _ h) _
  rw [phi_lab] at e
  simp only [idealTriangleCornerArc, mem_ofPred_eq] at hy
  rw [hy] at e
  generalize lab c.1 (cornerVertex c.2.1 + 1 + 2) = n at e
  fin_cases n <;> simp [phi, lab, Fin.sum_univ_three, Pi.single_apply, ibary] at e

/-- `½ ∈ I`. -/
def half : I := ⟨1 / 2, by norm_num, by norm_num⟩

theorem trainTrackSwitch_spec {Δ : CombinatorialTriangulation} (R : Δ.IdealRealization X)
    (e : Δ.Edge) : ∃ f i, Δ.side f i = e ∧
      ∃ h, R.trainTrackSwitch e = R.toFun ⟨f, ⟨triangleEdge i half, h⟩⟩ := by
  refine ⟨_, _, ?_, _, rfl⟩
  exact Subtype.property (p := fun q : Δ.Face × Fin 3 => Δ.side q.1 q.2 = e) _

/-- The switch on the edge `e` lies on `τ_λ` (on the branch of the corner `{i, i+1}` of a side
`(f, i)` carrying `e`) and on the edge `e`.
Catalogue: qt-con-train-track-dual-to-an-ideal-triangulation. -/
theorem trainTrackSwitch_mem {Δ : CombinatorialTriangulation} (R : Δ.IdealRealization X)
    (e : Δ.Edge) : R.trainTrackSwitch e ∈ R.trainTrack ∩ R.edge e := by
  obtain ⟨f, i, hfi, h, he⟩ := trainTrackSwitch_spec R e
  rw [he]
  refine ⟨mem_iUnion.2 ⟨Δ.sideCorner f i false, _, ⟨rfl, ?_⟩, rfl⟩, _, rfl, i, half, hfi, rfl⟩
  have hc : ∀ i : Fin 3, cornerVertex s(i, i + 1) + 1 + 2 = i + 1 := by decide
  change (triangleEdge i half).1 (cornerVertex s(i, i + 1) + 1 + 2) = 1 / 2
  rw [hc, triangleEdge_apply]
  fin_cases i <;> norm_num [half, Pi.single_apply]

/-- On `∂Δ³` the switches of the six edges are distinct: `τ_λ` has `n = 6` switches.
Catalogue: qt-con-train-track-dual-to-an-ideal-triangulation. -/
theorem tetra_card_switch (R : tetra.IdealRealization X) :
    Function.Injective R.trainTrackSwitch ∧ Nat.card (range R.trainTrackSwitch) = 6 := by
  have key : ∀ (f : Fin 4) (i : Fin 3) (m : Fin 4),
      phi f (triangleEdge i half).1 m ≠ 0 ↔ m = lab f i ∨ m = lab f (i + 1) := by
    intro f i m
    have hne : lab f i ≠ lab f (i + 1) := by revert f i; decide
    rw [phi_triangleEdge]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, half]
    split_ifs with h₁ h₂ <;> simp_all; norm_num
  have hinj : Function.Injective R.trainTrackSwitch := by
    intro e e' hee'
    obtain ⟨f, i, rfl, h, he⟩ := trainTrackSwitch_spec R e
    obtain ⟨g, j, rfl, h', he'⟩ := trainTrackSwitch_spec R e'
    rw [he, he'] at hee'
    have hp : phi f (triangleEdge i half).1 = phi g (triangleEdge j half).1 :=
      tetra_phi_eq_ideal R _ _ hee'
    have h₁ := (key g j (lab f i)).1 (by rw [← hp]; exact (key f i _).2 (Or.inl rfl))
    have h₂ := (key g j (lab f (i + 1))).1 (by rw [← hp]; exact (key f i _).2 (Or.inr rfl))
    clear he he' hee' hp h h'
    revert f g i j
    decide
  refine ⟨hinj, ?_⟩
  rw [← Nat.card_congr (Equiv.ofInjective _ hinj)]
  show Nat.card (Fin 6) = 6
  simp

/-- `H(λ; ℤ) ≅ ℤⁿ`: its rank is the number `n` of edges.
Catalogue: qt-con-group-of-integer-edge-weight-assignments-h-z. -/
theorem finrank_edgeWeights (Δ : CombinatorialTriangulation) :
    Module.finrank ℤ Δ.EdgeWeights = Fintype.card Δ.Edge :=
  Module.finrank_fintype_fun_eq_card ℤ

/-- For the once-punctured torus `H(λ; ℤ) ≅ ℤ³`.
Catalogue: qt-con-group-of-integer-edge-weight-assignments-h-z. -/
theorem puncturedTorus_edgeWeights : Nonempty (puncturedTorus.EdgeWeights ≃ₗ[ℤ] (Fin 3 → ℤ)) :=
  ⟨LinearEquiv.refl ℤ _⟩

/-- `Ω(k, k) = 0`.
Catalogue: qt-def-thurston-intersection-form. -/
theorem thurstonForm_self (Δ : CombinatorialTriangulation) (k : Δ.Corner → ℤ) :
    Δ.thurstonForm k k = 0 := by
  simp [thurstonForm, mul_comm]

/-- Once-punctured torus: with `α`, `β` the indicators of the corners `{0, 1}` (at `v₁`) and
`{0, 2}` (at `v₀`), `Ω(α, β) = ½ · 2 = 1` (`{0, 1}` is right of `{0, 2}` at the side `0` of
each face).
Catalogue: qt-def-thurston-intersection-form. -/
theorem puncturedTorus_thurstonForm :
    puncturedTorus.thurstonForm (fun c => if cornerVertex c.2.1 = 1 then 1 else 0)
      (fun c => if cornerVertex c.2.1 = 0 then 1 else 0) = 1 := by
  simp [thurstonForm, Fintype.sum_prod_type, Fin.sum_univ_three, sideCorner, cornerVertex]

/-- `η_v(c) = 1` at the puncture of `c`.
Catalogue: qt-def-puncture-weight-system. -/
theorem punctureWeight_self (Δ : CombinatorialTriangulation) (c : Δ.Corner) :
    Δ.punctureWeight (Quot.mk _ c) c = 1 := by
  simp [punctureWeight]

/-- `η_v` satisfies the switch condition at every edge (it lies in `W(τ_λ; ℤ)`).
Catalogue: qt-def-puncture-weight-system. -/
theorem punctureWeight_switch (Δ : CombinatorialTriangulation) (v : Δ.Puncture) (T T' : Δ.Face)
    (i j : Fin 3) (h : Δ.side T i = Δ.side T' j) :
    Δ.punctureWeight v (Δ.sideCorner T i false) + Δ.punctureWeight v (Δ.sideCorner T i true) =
      Δ.punctureWeight v (Δ.sideCorner T' j false) +
        Δ.punctureWeight v (Δ.sideCorner T' j true) := by
  by_cases hne : (T, i) = (T', j)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hne; rfl
  have h₁ : (Quot.mk _ (Δ.sideCorner T i false) : Δ.Puncture) =
      Quot.mk _ (Δ.sideCorner T' j true) :=
    Quot.sound ⟨T, T', i, j, hne, h, rfl, rfl⟩
  have h₂ : (Quot.mk _ (Δ.sideCorner T' j false) : Δ.Puncture) =
      Quot.mk _ (Δ.sideCorner T i true) :=
    Quot.sound ⟨T', T, j, i, Ne.symm hne, h.symm, rfl, rfl⟩
  unfold punctureWeight
  rw [h₁, ← h₂, add_comm]

/-- On `∂Δ³` the corners `{0, 1}` and `{1, 2}` of a face sit at different punctures.
Catalogue: qt-def-puncture-weight-system. -/
theorem tetra_punctureWeight_eq_zero :
    tetra.punctureWeight (Quot.mk _ (((0 : Fin 4) : tetra.Face), ⟨s(0, 1), by decide⟩))
      (((0 : Fin 4) : tetra.Face), ⟨s(1, 2), by decide⟩) = 0 := by
  have resp : ∀ c c', tetra.CornerAdj c c' →
      lab c.1 (cornerVertex c.2.1) = lab c'.1 (cornerVertex c'.2.1) := by
    rintro c c' ⟨f, g, i, j, hne, hs, rfl, rfl⟩
    revert f g i j
    decide
  simp only [punctureWeight]
  refine if_neg fun h => ?_
  have := congrArg (Quot.lift (fun c : tetra.Corner => lab c.1 (cornerVertex c.2.1)) resp) h
  change lab 0 (cornerVertex s(1, 2)) = lab 0 (cornerVertex s(0, 1)) at this
  exact absurd this (by decide)

/-- `τ` has fixed points as soon as `λ` has a face: the cover is branched.
Catalogue: qt-con-branched-double-cover-s-and-its-covering-involution. -/
theorem exists_invol_eq {X : Type} [TopologicalSpace X] {Δ : CombinatorialTriangulation}
    {R : Δ.IdealRealization X} (D : CutBranchedCover R.dualGraph R.dualVertices) (f : Δ.Face) : ∃ y, D.inv y = y := by
  obtain ⟨y, hy⟩ := D.surjective (R.toFun ⟨f, ibary⟩)
  exact ⟨y, (D.inv_eq_iff y).2 (by rw [hy]; exact (bary_mem_dualGraph R f).2)⟩

/-- With no faces (the empty surface) the cover is empty.
Catalogue: qt-con-branched-double-cover-s-and-its-covering-involution. -/
theorem isEmpty_branchedDoubleCover {X : Type} [TopologicalSpace X]
    {Δ : CombinatorialTriangulation} [IsEmpty Δ.Face] {R : Δ.IdealRealization X}
    (D : CutBranchedCover R.dualGraph R.dualVertices) : IsEmpty D.Cover :=
  ⟨fun y => by obtain ⟨x, -⟩ := R.isQuotientMap.surjective (D.proj y); exact isEmptyElim x.1⟩

/-- The empty combinatorial triangulation: no edges, no faces. -/
abbrev emptyTri : CombinatorialTriangulation where
  Edge := Empty
  Face := Empty
  side f := f.elim
  card_side e := e.elim

/-- The degenerate branched double cover: the empty cover of the empty ideal triangulation. -/
def emptyBranchedDoubleCover : CutBranchedCover (idealRealization emptyTri).dualGraph
    (idealRealization emptyTri).dualVertices where
  Cover := Empty
  proj := ⟨Empty.elim, continuous_of_discreteTopology⟩
  inv := Homeomorph.refl Empty
  proj_inv y := y.elim
  inv_inv y := y.elim
  surjective x := Quot.inductionOn x fun y => y.1.elim
  fiber y := y.elim
  inv_eq_iff y := y.elim
  isCoveringMapOn x := Quot.inductionOn x fun y => y.1.elim
  isClosedMap s _ := by rw [Set.eq_empty_of_isEmpty s, Set.image_empty]; exact isClosed_empty
  sheet y := y.1.elim
  isLocallyConstant _ := isOpen_discrete _
  sheet_inv y := y.1.elim
  mem_closure y := y.elim

end BonahonTriangulationSanity

noncomputable section

open Set Filter Topology

namespace BonahonTriangulationRouteModels

variable {X : Type} [TopologicalSpace X]

/-- The curve `w² = s(x)` in `X × ℂ`. -/
def sqCurve (s : X → ℂ) : Set (X × ℂ) := {p | p.2 ^ 2 = s p.1}

/-- A complex number with square in the slit plane has nonzero real part. -/
theorem re_ne_zero_of_sq_mem {w : ℂ} (h : w ^ 2 ∈ Complex.slitPlane) : w.re ≠ 0 := by
  intro h0
  rw [Complex.mem_slitPlane_iff] at h
  rcases h with h | h
  · simp [sq, Complex.mul_re, h0] at h; nlinarith [sq_nonneg w.im]
  · simp [sq, Complex.mul_im, h0] at h

/-- The square root used for the branches. -/
def csqrt (z : ℂ) : ℂ := z ^ (2⁻¹ : ℂ)

/-- `csqrt z` squares to `z`. -/
theorem csqrt_sq (z : ℂ) : csqrt z ^ 2 = z := by
  simpa [csqrt] using Complex.cpow_nat_inv_pow z (n := 2)

/-- `Im (w²) = 2 Re w Im w`. -/
theorem re_im_of_sq (w : ℂ) : (w ^ 2).im = 2 * w.re * w.im := by
  simp [sq, Complex.mul_im]; ring

variable (s : X → ℂ)

/-- The projection `(x, w) ↦ x`. -/
def sqProj : C(sqCurve s, X) := ⟨fun y => y.1.1, continuous_fst.comp continuous_subtype_val⟩

/-- The involution `(x, w) ↦ (x, -w)`. -/
def sqInv : sqCurve s ≃ₜ sqCurve s where
  toFun y := ⟨(y.1.1, -y.1.2), show (-y.1.2) ^ 2 = s y.1.1 from (neg_sq _).trans y.2⟩
  invFun y := ⟨(y.1.1, -y.1.2), show (-y.1.2) ^ 2 = s y.1.1 from (neg_sq _).trans y.2⟩
  left_inv y := Subtype.ext (Prod.ext rfl (neg_neg _))
  right_inv y := Subtype.ext (Prod.ext rfl (neg_neg _))
  continuous_toFun := Continuous.subtype_mk ((continuous_fst.comp continuous_subtype_val).prodMk
    (continuous_snd.comp continuous_subtype_val).neg) _
  continuous_invFun := Continuous.subtype_mk ((continuous_fst.comp continuous_subtype_val).prodMk
    (continuous_snd.comp continuous_subtype_val).neg) _

/-- The sheet of a point off `Γ`: `0` if `Re w > 0`, else `1`. -/
def sqSheet (Γ : Set X) (y : sqProj s ⁻¹' Γᶜ) : ZMod 2 := if 0 < y.1.1.2.re then 0 else 1

variable {s}

/-- The curve `w² = s(x)` is closed in `X × ℂ`. -/
theorem isClosed_sqCurve (hs : Continuous s) : IsClosed (sqCurve s) :=
  isClosed_eq (continuous_snd.pow 2) (hs.comp continuous_fst)

/-- The projection of `w² = s(x)` to `X` is closed: `z ↦ z²` is proper. -/
theorem isClosedMap_sqProj (hs : Continuous s) : IsClosedMap (sqProj s) := by
  intro C hC
  have h1 : IsClosed (Subtype.val '' C) :=
    (isClosed_sqCurve hs).isClosedEmbedding_subtypeVal.isClosedMap _ hC
  have hq : IsProperMap (fun w : ℂ => w ^ 2) := by
    have := (Polynomial.X ^ 2 : Polynomial ℂ).isProperMap_eval
      (by rw [Polynomial.degree_X_pow]; norm_num)
    simpa only [Polynomial.eval_pow, Polynomial.eval_X] using this
  have h2 := (isProperMap_id.prodMap hq).isClosedMap _ h1
  have : sqProj s '' C = (fun x => (x, s x)) ⁻¹'
      (Prod.map id (fun w : ℂ => w ^ 2) '' (Subtype.val '' C)) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.1, ⟨y, hy, rfl⟩, Prod.ext rfl y.2⟩
    · rintro ⟨p, ⟨y, hy, rfl⟩, hp⟩
      exact ⟨y, hy, congrArg Prod.fst hp⟩
  rw [this]
  exact h2.preimage (continuous_id.prodMk hs)

/-- Two points of the curve over one point of `X` have `w' = ±w`. -/
theorem sq_eq_or (y y' : sqCurve s) (h : y.1.1 = y'.1.1) : y'.1.2 = y.1.2 ∨ y'.1.2 = -y.1.2 := by
  have := y.2; have := y'.2
  simp only [sqCurve, mem_ofPred_eq] at *
  exact sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [y'.2, y.2, h])

/-- Off the zeros of `s` the projection is evenly covered with fibre `Bool`: the sheets are
`w = ±√s(x₀) √(s(x)/s(x₀))` over `s(x)/s(x₀) ∈ ℂ ∖ (-∞, 0]`. -/
theorem isEvenlyCovered_sqProj (hs : Continuous s) (x₀ : X) (h₀ : s x₀ ≠ 0) :
    IsEvenlyCovered (sqProj s) x₀ Bool := by
  set U : Set X := {x | s x / s x₀ ∈ Complex.slitPlane}
  have hU : IsOpen U := Complex.isOpen_slitPlane.preimage (hs.div_const _)
  set g : X → ℂ := fun x => csqrt (s x₀) * csqrt (s x / s x₀)
  have hg : ContinuousOn g U := continuousOn_const.mul fun x hx =>
    ((continuousAt_cpow_const hx).comp (f := fun x => s x / s x₀)
      (hs.div_const _).continuousAt).continuousWithinAt
  have hg2 : ∀ x, g x ^ 2 = s x := fun x => by
    simp only [g, mul_pow, csqrt_sq]; field_simp
  have hg0 : ∀ x ∈ U, g x ≠ 0 := fun x hx h => by
    have := hg2 x; rw [h] at this
    exact Complex.slitPlane_ne_zero hx (by rw [← this]; simp)
  have hw : ∀ y : sqProj s ⁻¹' U, y.1.1.2 = g y.1.1.1 ∨ y.1.1.2 = -g y.1.1.1 := fun y =>
    sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [hg2]; exact y.1.2)
  have hgc : Continuous fun y : sqProj s ⁻¹' U => g y.1.1.1 :=
    hg.comp_continuous ((continuous_fst.comp continuous_subtype_val).comp continuous_subtype_val)
      fun y => y.2
  have hwc : Continuous fun y : sqProj s ⁻¹' U => y.1.1.2 :=
    (continuous_snd.comp continuous_subtype_val).comp continuous_subtype_val
  let b : sqProj s ⁻¹' U → Bool := fun y => decide (y.1.1.2 = g y.1.1.1)
  have hb : Continuous b := by
    refine (IsLocallyConstant.iff_isOpen_fiber.2 fun c => ?_).continuous
    have e : b ⁻¹' {c} = {y | y.1.1.2 ≠ (if c then -1 else 1) * g y.1.1.1} := by
      ext y
      have : g y.1.1.1 ≠ 0 := hg0 _ y.2
      rcases hw y with h | h <;> cases c <;>
        simp [b, h, this, neg_eq_iff_eq_neg, CharZero.eq_neg_self_iff, CharZero.neg_eq_self_iff]
    rw [e]
    exact isOpen_ne_fun hwc (continuous_const.mul hgc)
  refine ⟨inferInstance, U, by simp [U, div_self h₀, Complex.one_mem_slitPlane], hU,
    hU.preimage (sqProj s).continuous, ⟨⟨fun y => (⟨y.1.1.1, y.2⟩, b y), fun p =>
      ⟨⟨(p.1.1, (if p.2 then 1 else -1) * g p.1.1), by
        simp only [sqCurve, mem_ofPred_eq, mul_pow, hg2]; split_ifs <;> simp⟩, p.1.2⟩, ?_, ?_⟩,
      ?_, ?_⟩, fun _ => rfl⟩
  · intro y
    have : g y.1.1.1 ≠ 0 := hg0 _ y.2
    rcases hw y with h | h <;> ext <;>
      simp [b, h, this, CharZero.eq_neg_self_iff, CharZero.neg_eq_self_iff]
  · rintro ⟨x, c⟩
    have : g x.1 ≠ 0 := hg0 _ x.2
    cases c <;>
      simp [b, this, neg_eq_iff_eq_neg, CharZero.eq_neg_self_iff, CharZero.neg_eq_self_iff]
  · exact (Continuous.subtype_mk ((continuous_fst.comp continuous_subtype_val).comp
      continuous_subtype_val) _).prodMk hb
  · refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_subtype_val.comp
      continuous_fst |>.prodMk ?_) _) _
    have hc : Continuous fun p : U × Bool => (if p.2 then (1 : ℂ) else -1) :=
      (continuous_of_discreteTopology (f := fun b : Bool => if b then (1 : ℂ) else -1)).comp
        continuous_snd
    exact hc.mul (hg.comp_continuous (continuous_subtype_val.comp continuous_fst) fun p => p.1.2)

/-- The projection is a covering map off the zeros `B` of `s`. -/
theorem isCoveringMapOn_sqProj (hs : Continuous s) (B : Set X) (hB : ∀ x, x ∈ B ↔ s x = 0) :
    IsCoveringMapOn (sqProj s) Bᶜ := fun x hx =>
  (isEvenlyCovered_sqProj hs x ((hB x).not.1 hx)).to_isEvenlyCovered_preimage

/-- Off `Γ = s⁻¹(-∞, 0]` a point of the curve has `Re w ≠ 0`. -/
theorem re_ne_zero_of_not_mem {Γ : Set X} (hΓ : ∀ x, x ∈ Γ ↔ s x ∉ Complex.slitPlane)
    (y : sqProj s ⁻¹' Γᶜ) : y.1.1.2.re ≠ 0 := by
  refine re_ne_zero_of_sq_mem ?_
  have h2 : sqProj s y.1 ∉ Γ := y.2
  have e : y.1.1.2 ^ 2 = s y.1.1.1 := y.1.2
  rw [hΓ, not_not] at h2
  rw [e]; exact h2

/-- The sign of `Re w` is locally constant off `Γ`. -/
theorem isLocallyConstant_sqSheet {Γ : Set X} (hΓ : ∀ x, x ∈ Γ ↔ s x ∉ Complex.slitPlane) :
    IsLocallyConstant (sqSheet s Γ) := by
  have hc : Continuous fun y : sqProj s ⁻¹' Γᶜ => y.1.1.2.re :=
    Complex.continuous_re.comp ((continuous_snd.comp continuous_subtype_val).comp
      continuous_subtype_val)
  refine IsLocallyConstant.iff_exists_open _ |>.2 fun y => ?_
  rcases (re_ne_zero_of_not_mem hΓ y).lt_or_gt with h | h
  · exact ⟨{y' | y'.1.1.2.re < 0}, isOpen_lt hc continuous_const, h, fun y' hy' => by
      simp only [sqSheet, if_neg (not_lt.2 h.le),
        if_neg (not_lt.2 (show y'.1.1.2.re < 0 from hy').le)]⟩
  · exact ⟨{y' | 0 < y'.1.1.2.re}, isOpen_lt continuous_const hc, h, fun y' hy' => by
      simp only [sqSheet, if_pos h, if_pos (show 0 < y'.1.1.2.re from hy')]⟩

/-- Every point of the curve over `Γ` is a limit of points off `Γ` of either sheet. -/
theorem exists_approx (hs : Continuous s) {Γ : Set X}
    (hΓ : ∀ x, x ∈ Γ ↔ s x ∉ Complex.slitPlane)
    (hcl : ∀ x ∈ Γ, ∀ ε : ℝ, ε ≠ 0 → ∃ φ : ℝ → X, Tendsto φ (𝓝[>] 0) (𝓝 x) ∧
      ∀ᶠ t in 𝓝[>] 0, 0 < ε * (s (φ t)).im)
    (y : sqCurve s) (hy : y.1.1 ∈ Γ) (i : ZMod 2) :
    ∃ φ : ℝ → X, ∃ ρ : ℝ → ℂ, Tendsto φ (𝓝[>] 0) (𝓝 y.1.1) ∧
      Tendsto ρ (𝓝[>] 0) (𝓝 y.1.2) ∧
      ∀ᶠ t in 𝓝[>] 0, ρ t ^ 2 = s (φ t) ∧ (s (φ t)).im ≠ 0 ∧ (0 < (ρ t).re ↔ i = 0) := by
  have hyw : y.1.2 ^ 2 = s y.1.1 := y.2
  by_cases hw : y.1.2 = 0
  · obtain ⟨φ, hφ, hpos⟩ := hcl _ hy 1 one_ne_zero
    have hsx : s y.1.1 = 0 := by rw [← hyw, hw]; ring
    set r : ℝ → ℂ := fun t => csqrt (s (φ t))
    have hr : Tendsto r (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt csqrt 0 :=
        Complex.continuousAt_cpow_const_of_re_pos (Or.inl le_rfl) (by norm_num)
      have h0 : csqrt 0 = 0 := by simp [csqrt]
      rw [← h0]
      refine hc.tendsto.comp ?_
      rw [← hsx]
      exact (hs.tendsto _).comp hφ
    refine ⟨φ, fun t => (if (0 < (r t).re ↔ i = 0) then 1 else -1) * r t, hφ, ?_, ?_⟩
    · rw [hw]
      refine squeeze_zero_norm (fun t => ?_) (tendsto_zero_iff_norm_tendsto_zero.1 hr)
      split_ifs <;> simp
    · filter_upwards [hpos] with t ht
      have him : (s (φ t)).im ≠ 0 := by rw [one_mul] at ht; exact ht.ne'
      have hr2 : r t ^ 2 = s (φ t) := csqrt_sq _
      have hre : (r t).re ≠ 0 := re_ne_zero_of_sq_mem (by
        rw [hr2]; exact Complex.mem_slitPlane_iff.2 (Or.inr him))
      refine ⟨by split_ifs <;> simp [hr2], him, ?_⟩
      split_ifs with hc
      · simpa using hc
      · simp only [neg_one_mul, Complex.neg_re]
        rcases hre.lt_or_gt with h | h
        · have a : 0 < -(r t).re := by linarith
          have b : ¬ 0 < (r t).re := by linarith
          tauto
        · have a : ¬ 0 < -(r t).re := by linarith
          tauto
  · have hsx : s y.1.1 ≠ 0 := by rw [← hyw]; exact pow_ne_zero 2 hw
    have hns := (hΓ _).1 hy
    have hre : y.1.2.re = 0 := by
      by_contra h
      apply hns
      rw [← hyw, Complex.mem_slitPlane_iff]
      by_cases him : y.1.2.im = 0
      · left; simp [sq, Complex.mul_re, him]; positivity
      · right; rw [re_im_of_sq]; simp [h, him]
    have him : y.1.2.im ≠ 0 := fun h => hw (Complex.ext hre h)
    obtain ⟨φ, hφ, hpos⟩ := hcl _ hy ((if i = 0 then 1 else -1) * y.1.2.im)
      (mul_ne_zero (by split_ifs <;> norm_num) him)
    set ρ : ℝ → ℂ := fun t => y.1.2 * csqrt (s (φ t) / s y.1.1)
    have hρ : Tendsto ρ (𝓝[>] 0) (𝓝 y.1.2) := by
      have hc : ContinuousAt csqrt 1 := continuousAt_cpow_const Complex.one_mem_slitPlane
      have h1 : csqrt 1 = 1 := by simp [csqrt]
      have h2 : Tendsto (fun t => s (φ t) / s y.1.1) (𝓝[>] 0) (𝓝 1) := by
        simpa [div_self hsx] using ((hs.tendsto _).comp hφ).div_const (s y.1.1)
      have := hc.tendsto.comp h2
      rw [h1] at this
      simpa using this.const_mul y.1.2
    have hev : ∀ᶠ t in 𝓝[>] 0, 0 < y.1.2.im * (ρ t).im := by
      have : Tendsto (fun t => y.1.2.im * (ρ t).im) (𝓝[>] 0) (𝓝 (y.1.2.im * y.1.2.im)) :=
        ((Complex.continuous_im.tendsto _).comp hρ).const_mul _
      exact this.eventually (lt_mem_nhds (mul_self_pos.2 him))
    refine ⟨φ, ρ, hφ, hρ, ?_⟩
    filter_upwards [hpos, hev] with t ht hv
    have hρ2 : ρ t ^ 2 = s (φ t) := by
      simp only [ρ, mul_pow, csqrt_sq, hyw]; field_simp
    have hne : (s (φ t)).im ≠ 0 := fun h0 => by rw [h0, mul_zero] at ht; exact lt_irrefl _ ht
    have hsim := re_im_of_sq (ρ t)
    rw [hρ2] at hsim
    rw [hsim] at ht
    have key : 0 < (2 * ((if i = 0 then 1 else -1) * (ρ t).re)) * (y.1.2.im * (ρ t).im) := by
      linarith [show (if i = 0 then (1 : ℝ) else -1) * y.1.2.im * (2 * (ρ t).re * (ρ t).im) =
        (2 * ((if i = 0 then 1 else -1) * (ρ t).re)) * (y.1.2.im * (ρ t).im) by ring]
    have k2 := (mul_pos_iff_of_pos_right hv).1 key
    refine ⟨hρ2, hne, ?_⟩
    split_ifs at k2 with hi
    · exact ⟨fun _ => hi, fun _ => by linarith⟩
    · exact ⟨fun h => by linarith, fun h => absurd h hi⟩

/-- Both sheets accumulate at every point of the curve over `Γ`. -/
theorem mem_closure_sqSheet (hs : Continuous s) {Γ : Set X}
    (hΓ : ∀ x, x ∈ Γ ↔ s x ∉ Complex.slitPlane)
    (hcl : ∀ x ∈ Γ, ∀ ε : ℝ, ε ≠ 0 → ∃ φ : ℝ → X, Tendsto φ (𝓝[>] 0) (𝓝 x) ∧
      ∀ᶠ t in 𝓝[>] 0, 0 < ε * (s (φ t)).im)
    (y : sqCurve s) (hy : sqProj s y ∈ Γ) (i : ZMod 2) :
    y ∈ closure (Subtype.val '' (sqSheet s Γ ⁻¹' {i})) := by
  obtain ⟨φ, ρ, hφ, hρ, hev⟩ := exists_approx hs hΓ hcl y hy i
  rw [mem_closure_iff_nhds]
  intro V hV
  obtain ⟨u, hu, huV⟩ := (mem_nhds_subtype _ _ _).1 hV
  have hT : Tendsto (fun t => (φ t, ρ t)) (𝓝[>] 0) (𝓝 y.1) := by
    rw [show y.1 = (y.1.1, y.1.2) from rfl, nhds_prod_eq]; exact hφ.prodMk hρ
  obtain ⟨t, ht, h2, hne, hsh⟩ := ((hT.eventually hu).and hev).exists
  have hnot : (φ t) ∉ Γ := fun h =>
    (hΓ _).1 h (Complex.mem_slitPlane_iff.2 (Or.inr hne))
  refine ⟨⟨(φ t, ρ t), h2⟩, huV ht, ⟨⟨(φ t, ρ t), h2⟩, hnot⟩, ?_, rfl⟩
  simp only [mem_preimage, mem_singleton_iff, sqSheet]
  split_ifs with h
  · exact (hsh.1 h).symm
  · have : i ≠ 0 := fun h' => h (hsh.2 h')
    revert this; generalize i = j; revert j; decide

/-- The double cover `w² = s(x)` of `X`, branched over the zeros `B` of `s` and cut along
`Γ = s⁻¹(-∞, 0]`, the sheets being the signs of `Re w`. -/
def sqCover (hs : Continuous s) (Γ B : Set X) (hB : ∀ x, x ∈ B ↔ s x = 0)
    (hΓ : ∀ x, x ∈ Γ ↔ s x ∉ Complex.slitPlane)
    (hcl : ∀ x ∈ Γ, ∀ ε : ℝ, ε ≠ 0 → ∃ φ : ℝ → X, Tendsto φ (𝓝[>] 0) (𝓝 x) ∧
      ∀ᶠ t in 𝓝[>] 0, 0 < ε * (s (φ t)).im) : CutBranchedCover Γ B where
  Cover := sqCurve s
  proj := sqProj s
  inv := sqInv s
  proj_inv _ := rfl
  inv_inv _ := Subtype.ext (Prod.ext rfl (neg_neg _))
  surjective x := ⟨⟨(x, csqrt (s x)), csqrt_sq _⟩, rfl⟩
  fiber y y' h := (sq_eq_or y y' h).imp (fun e => Subtype.ext (Prod.ext h.symm e))
    fun e => Subtype.ext (Prod.ext h.symm e)
  inv_eq_iff y := by
    have hyw : y.1.2 ^ 2 = s y.1.1 := y.2
    change _ ↔ y.1.1 ∈ B
    rw [hB, ← hyw]
    constructor
    · intro h
      have : -y.1.2 = y.1.2 := congrArg (fun z : sqCurve s => z.1.2) h
      rw [CharZero.neg_eq_self_iff.1 this]; ring
    · intro h
      exact Subtype.ext (Prod.ext rfl (by
        change -y.1.2 = y.1.2
        rw [pow_eq_zero_iff two_ne_zero |>.1 h, neg_zero]))
  isCoveringMapOn := isCoveringMapOn_sqProj hs B hB
  isClosedMap := isClosedMap_sqProj hs
  sheet := sqSheet s Γ
  isLocallyConstant := isLocallyConstant_sqSheet hΓ
  sheet_inv y := by
    have h := re_ne_zero_of_not_mem hΓ y
    simp only [sqSheet]
    change (if 0 < (-y.1.1.2).re then (0 : ZMod 2) else 1) = _
    rw [Complex.neg_re]
    rcases h.lt_or_gt with h | h
    · rw [if_pos (by linarith), if_neg (by linarith)]; decide
    · rw [if_neg (by linarith), if_pos h]; decide
  mem_closure := mem_closure_sqSheet hs hΓ hcl

open BonahonTriangulationSanity CombinatorialTriangulation

/-- `P = (3x₀ - 1)(3x₁ - 1)(3x₂ - 1)`. -/
def polP (y : Fin 3 → ℝ) : ℝ := (3 * y 0 - 1) * (3 * y 1 - 1) * (3 * y 2 - 1)

/-- `Q = (x₀ - x₁)(x₁ - x₂)(x₂ - x₀)`. -/
def polQ (y : Fin 3 → ℝ) : ℝ := (y 0 - y 1) * (y 1 - y 2) * (y 2 - y 0)

/-- The sign `(-1)^f` of the face `f`. -/
def sgn (f : Fin 2) : ℝ := if f = 0 then 1 else -1

/-- `s = P + (-1)^f i Q` on the face `f`. -/
def faceS (f : Fin 2) (y : Fin 3 → ℝ) : ℂ := (polP y : ℂ) + ((sgn f * polQ y : ℝ) : ℂ) * Complex.I

/-- The real part of `s` on a face is `P`. -/
@[simp] theorem faceS_re (f : Fin 2) (y : Fin 3 → ℝ) : (faceS f y).re = polP y := by
  simp [faceS]

/-- The imaginary part of `s` on a face is `(-1)^f Q`. -/
@[simp] theorem faceS_im (f : Fin 2) (y : Fin 3 → ℝ) : (faceS f y).im = sgn f * polQ y := by
  simp [faceS]

/-- The punctured torus glued from two ideal triangles. -/
abbrev TorusX : Type := Quot (idealRel puncturedTorus)

/-- The function `s : X → ℂ` whose square root is the cover. -/
def torusS : TorusX → ℂ := Quot.lift (fun z => faceS z.1 z.2.1.1) (by
  rintro a b ⟨f, g, i, j, t, hne, hs, hf, ha, hg, hb⟩
  change i = j at hs
  subst hs
  have hfg : f ≠ g := fun h => hne (by rw [h])
  show faceS a.1 a.2.1.1 = faceS b.1 b.2.1.1
  rw [ha, hb, hf, hg]
  apply Complex.ext <;>
  fin_cases i <;> fin_cases f <;> fin_cases g <;>
    simp_all [triangleEdge, polP, polQ, sgn, Pi.single_apply, unitInterval.coe_symm_eq] <;> ring)

/-- `s` is continuous on the glued surface. -/
theorem continuous_torusS : Continuous torusS := by
  refine continuous_quot_lift _ (continuous_sigma fun f => ?_)
  have hc : ∀ k : Fin 3, Continuous fun y : {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1} =>
      y.1.1 k := fun k => (continuous_apply k).comp (continuous_subtype_val.comp
        continuous_subtype_val)
  have h0 := hc 0; have h1 := hc 1; have h2 := hc 2
  simp only [faceS, polP, polQ]
  fun_prop

/-- If `Q = 0` two coordinates agree, `x_i = x_{i+1}`, and then `P = -2 (3 x_i - 1)³`. -/
theorem cube_eq_of (y : Fin 3 → ℝ) (h : y 0 + y 1 + y 2 = 1) (hQ : polQ y = 0) :
    ∃ i : Fin 3, y i = y (i + 1) ∧ polP y = -2 * (3 * y i - 1) ^ 3 := by
  simp only [polQ, mul_eq_zero] at hQ
  rcases hQ with (hQ | hQ) | hQ
  · refine ⟨0, by simp; linarith, ?_⟩
    have e1 : y 1 = y 0 := by linarith
    have e2 : y 2 = 1 - 2 * y 0 := by linarith
    simp only [polP, e1, e2]; ring
  · refine ⟨1, by simp; linarith, ?_⟩
    have e1 : y 2 = y 1 := by linarith
    have e2 : y 0 = 1 - 2 * y 1 := by linarith
    simp only [polP, e1, e2]; norm_num; ring
  · refine ⟨2, by simp; linarith, ?_⟩
    have e1 : y 0 = y 2 := by linarith
    have e2 : y 1 = 1 - 2 * y 2 := by linarith
    simp only [polP, e1, e2]; norm_num; ring

/-- On `Δ²`, `P = Q = 0` exactly at the barycentre. -/
theorem alg_B (y : Fin 3 → ℝ) (h : y 0 + y 1 + y 2 = 1) :
    polP y = 0 ∧ polQ y = 0 ↔ y = fun _ => 1 / 3 := by
  constructor
  · rintro ⟨hP, hQ⟩
    obtain ⟨i, hi, hc⟩ := cube_eq_of y h hQ
    rw [hP] at hc
    have : (3 * y i - 1) ^ 3 = 0 := by linarith
    have := pow_eq_zero_iff (n := 3) (by norm_num) |>.1 this
    funext k
    fin_cases i <;> fin_cases k <;> simp at hi this ⊢ <;> linarith
  · rintro rfl
    simp only [polP, polQ]; norm_num

/-- On `Δ²`, `Q = 0` and `P ≤ 0` exactly on the three segments of the dual graph. -/
theorem alg_Γ (y : Fin 3 → ℝ) (h0 : ∀ k, 0 ≤ y k) (h : y 0 + y 1 + y 2 = 1) :
    polQ y = 0 ∧ polP y ≤ 0 ↔ ∃ i : Fin 3, y ∈ segment ℝ (fun _ => (1 / 3 : ℝ))
      ((1 / 2 : ℝ) • (Pi.single i 1 + Pi.single (i + 1) 1)) := by
  constructor
  · rintro ⟨hQ, hP⟩
    obtain ⟨i, hi, hc⟩ := cube_eq_of y h hQ
    have hc3 : 0 ≤ (3 * y i - 1) ^ 3 := by linarith
    have hb := (Odd.pow_nonneg_iff (by decide)).1 hc3
    refine ⟨i, 3 - 6 * y i, 6 * y i - 2, ?_, by linarith, by ring, ?_⟩
    · have := h0 (i + 2)
      fin_cases i <;> simp at hi this ⊢ <;> linarith
    · have := h0 (i + 2)
      funext k
      fin_cases i <;> fin_cases k <;> simp [Pi.single_apply] at hi this ⊢ <;> linarith
  · rintro ⟨i, a, b, ha, hb, hab, hy⟩
    have e : ∀ k, y k = a / 3 + b / 2 * ((Pi.single i 1 + Pi.single (i + 1) 1 :
        Fin 3 → ℝ) k) := fun k => by
      rw [← hy]; simp; ring
    have e0 := e 0; have e1 := e 1; have e2 := e 2
    obtain rfl : a = 1 - b := by linarith
    have hb3 := pow_nonneg hb 3
    fin_cases i <;> simp [Pi.single_apply] at e0 e1 e2 <;>
      simp only [polP, polQ, e0, e1, e2] <;> constructor <;> ring_nf <;> nlinarith

/-- The realization `R` of the punctured torus. -/
abbrev torusR := idealRealization puncturedTorus

/-- The coordinates of a point of a face sum to `1`. -/
theorem sum_eq (z : Σ _ : puncturedTorus.Face, {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1}) :
    z.2.1.1 0 + z.2.1.1 1 + z.2.1.1 2 = 1 := by
  have := z.2.1.2.2; simpa [Fin.sum_univ_three] using this

/-- The face sign is nonzero. -/
theorem sgn_ne (f : Fin 2) : sgn f ≠ 0 := by unfold sgn; split_ifs <;> norm_num

/-- The vertices `B` of `Γ` are exactly the zeros of `s`. -/
theorem mem_B_iff (x : TorusX) : x ∈ torusR.dualVertices ↔ torusS x = 0 := by
  induction x using Quot.ind with
  | mk z =>
    constructor
    · rintro ⟨w, hw, hwx⟩
      rw [← hwx]
      show faceS w.1 w.2.1.1 = 0
      have := (alg_B _ (sum_eq w)).2 hw
      apply Complex.ext <;> simp [this.1, this.2]
    · intro h
      have h' : faceS z.1 z.2.1.1 = 0 := h
      have hP := congrArg Complex.re h'
      have hQ := congrArg Complex.im h'
      simp only [faceS_re, faceS_im, Complex.zero_re, Complex.zero_im, mul_eq_zero,
        sgn_ne, false_or] at hP hQ
      exact ⟨z, (alg_B _ (sum_eq z)).1 ⟨hP, hQ⟩, rfl⟩

/-- The dual graph `Γ` is exactly `s⁻¹(-∞, 0]`. -/
theorem mem_Γ_iff (x : TorusX) : x ∈ torusR.dualGraph ↔ torusS x ∉ Complex.slitPlane := by
  have key : ∀ z : Σ _ : puncturedTorus.Face, {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1},
      faceS z.1 z.2.1.1 ∉ Complex.slitPlane ↔ polQ z.2.1.1 = 0 ∧ polP z.2.1.1 ≤ 0 := by
    intro z
    rw [Complex.mem_slitPlane_iff, faceS_re, faceS_im]
    simp only [not_or, not_lt, not_not, mul_eq_zero, sgn_ne, false_or]
    exact and_comm
  induction x using Quot.ind with
  | mk z =>
    constructor
    · rintro ⟨w, hw, hwx⟩
      rw [← hwx]
      exact (key w).2 ((alg_Γ _ w.2.1.2.1 (sum_eq w)).2 hw)
    · intro h
      exact ⟨z, (alg_Γ _ z.2.1.2.1 (sum_eq z)).1 ((key z).1 h), rfl⟩

/-- `Q` after moving `d` from the coordinate `i + 1` to the coordinate `i`. -/
theorem polQ_perturb (y : Fin 3 → ℝ) (i : Fin 3) (hi : y i = y (i + 1)) (d : ℝ) :
    polQ (y + d • (Pi.single i 1 - Pi.single (i + 1) 1)) =
      2 * d * (d ^ 2 - (y i - y (i + 2)) ^ 2) := by
  fin_cases i <;> simp [polQ, Pi.single_apply] at hi ⊢ <;> rw [hi] <;> ring

/-- Every point of `Γ` is approached inside one face by points where `Im s` has any given sign. -/
theorem exists_approach (x : TorusX) (hx : x ∈ torusR.dualGraph) (ε : ℝ) (hε : ε ≠ 0) :
    ∃ φ : ℝ → TorusX, Tendsto φ (𝓝[>] 0) (𝓝 x) ∧
      ∀ᶠ t in 𝓝[>] 0, 0 < ε * (torusS (φ t)).im := by
  obtain ⟨z, hz, rfl⟩ := hx
  set y := z.2.1.1
  have hsum := sum_eq z
  have h0 : ∀ k, 0 ≤ y k := z.2.1.2.1
  obtain ⟨hQ, hP⟩ := (alg_Γ y h0 hsum).2 hz
  obtain ⟨i, hi, hc⟩ := cube_eq_of y hsum hQ
  have hb : 0 ≤ 3 * y i - 1 :=
    (Odd.pow_nonneg_iff (n := 3) (by decide)).1 (by linarith)
  have hc2 : 0 ≤ y (i + 2) := h0 _
  have hs3 : y i + y (i + 1) + y (i + 2) = 1 := by
    fin_cases i <;> simp at hi ⊢ <;> linarith
  set u := y i - y (i + 2)
  have hu : 0 ≤ u := by simp only [u]; linarith
  set g := ε * sgn z.1
  have hg : g ≠ 0 := mul_ne_zero hε (sgn_ne _)
  set ς : ℝ := if 0 < g then 1 else -1
  set κ : ℝ := if u = 0 then ς else -ς
  have hκ : κ = 1 ∨ κ = -1 := by simp only [κ, ς]; split_ifs <;> simp
  set D : ℝ → ℝ := fun t => κ * min |t| (1 / 8)
  have hDb : ∀ t, -(1 / 8) ≤ D t ∧ D t ≤ 1 / 8 := fun t => by
    have h1 : 0 ≤ min |t| (1 / 8) := le_min (abs_nonneg _) (by norm_num)
    have h2 : min |t| (1 / 8) ≤ 1 / 8 := min_le_right _ _
    rcases hκ with h | h <;> simp only [D, h] <;> constructor <;> linarith
  have hDc : Continuous D := continuous_const.mul (continuous_abs.min continuous_const)
  set v : Fin 3 → ℝ := Pi.single i 1 - Pi.single (i + 1) 1
  have hpt : ∀ t, (y + D t • v) ∈ stdSimplex ℝ (Fin 3) ∧ ∀ j, (y + D t • v) j ≠ 1 := by
    intro t
    obtain ⟨hD1, hD2⟩ := hDb t
    refine ⟨⟨fun k => ?_, ?_⟩, fun k => ?_⟩
    · fin_cases i <;> fin_cases k <;> simp [v, Pi.single_apply] at hi hc2 hs3 hb ⊢ <;> linarith
    · rw [Fin.sum_univ_three]
      fin_cases i <;> simp [v, Pi.single_apply] at hi hsum ⊢ <;> linarith
    · fin_cases i <;> fin_cases k <;> simp [v, Pi.single_apply] at hi hc2 hs3 hb ⊢ <;> linarith
  let pt : ℝ → Σ _ : puncturedTorus.Face, {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1} :=
    fun t => ⟨z.1, ⟨⟨y + D t • v, (hpt t).1⟩, (hpt t).2⟩⟩
  have hptc : Continuous pt := continuous_sigmaMk.comp (Continuous.subtype_mk
    (Continuous.subtype_mk (continuous_const.add (hDc.smul continuous_const)) _) _)
  have hpt0 : pt 0 = z := by
    have : D 0 = 0 := by simp [D]
    ext
    · rfl
    · simp only [pt, this, zero_smul, add_zero]; rfl
  refine ⟨fun t => Quot.mk _ (pt t), ?_, ?_⟩
  · have := (((continuous_quot_mk (r := idealRel puncturedTorus)).comp hptc).tendsto
      0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    have e : torusR.toFun z = Quot.mk _ (pt 0) := by rw [hpt0]; rfl
    rw [e]; exact this
  · have hm : 0 < min (1 / 8) (if u = 0 then 1 else u) := by
      refine lt_min (by norm_num) ?_
      split_ifs with h
      · norm_num
      · exact lt_of_le_of_ne hu (Ne.symm h)
    filter_upwards [Ioo_mem_nhdsGT hm] with t ⟨ht0, ht1⟩
    have hDt : D t = κ * t := by
      simp only [D, abs_of_pos ht0, min_eq_left (le_of_lt (lt_of_lt_of_le ht1 (min_le_left _ _)))]
    show 0 < ε * (faceS z.1 (y + D t • v)).im
    rw [faceS_im, polQ_perturb y i hi, hDt]
    have e : ε * (sgn z.1 * (2 * (κ * t) * ((κ * t) ^ 2 - u ^ 2))) =
        g * (2 * κ * t * (κ ^ 2 * t ^ 2 - u ^ 2)) := by simp only [g]; ring
    rw [e]
    have htu : u = 0 ∨ (0 < u ∧ t < u) := by
      by_cases h : u = 0
      · exact Or.inl h
      · refine Or.inr ⟨lt_of_le_of_ne hu (Ne.symm h), ?_⟩
        have := lt_of_lt_of_le ht1 (min_le_right _ _)
        rwa [if_neg h] at this
    have hgς : 0 < g * ς := by
      simp only [ς]
      split_ifs with h
      · rw [mul_one]; exact h
      · rw [mul_neg_one, neg_pos]; exact lt_of_le_of_ne (not_lt.1 h) hg
    have e2 : 2 * κ * t * (κ ^ 2 * t ^ 2 - u ^ 2) = 2 * κ * t * (t ^ 2 - u ^ 2) := by
      rcases hκ with h | h <;> rw [h] <;> ring
    rw [e2]
    rcases htu with h | ⟨hu0, htu⟩
    · have hκ' : κ = ς := by simp only [κ, if_pos h]
      rw [hκ', h, show g * (2 * ς * t * (t ^ 2 - 0 ^ 2)) = (g * ς) * (2 * t ^ 3) by ring]
      exact mul_pos hgς (by positivity)
    · have hκ' : κ = -ς := by simp only [κ, if_neg hu0.ne']
      have hsq : t ^ 2 < u ^ 2 := by nlinarith
      rw [hκ', show g * (2 * -ς * t * (t ^ 2 - u ^ 2)) = (g * ς) * (2 * (t * (u ^ 2 - t ^ 2)))
        by ring]
      exact mul_pos hgς (mul_pos two_pos (mul_pos ht0 (by linarith)))

/-- The branched double cover of the once-punctured torus cut along the dual graph `Γ`, built as
the square-root cover of the function `s = torusS`. The function `s` vanishes exactly
at the two barycentres (the vertices of `Γ`) and is real `≤ 0` exactly on the dual graph `Γ`;
the sheets are the signs of `Re w`, swapped across every edge of `Γ`. Here `g = p = 1`, with
`4g + 2p - 4 = 2` branch points.
Here `k = 2g + p - 3 = 0`, so the `k` hyperelliptic blocks of Proposition 5 are absent in this
example (Bonahon–Liu, Proposition 5, p.6, and its proof, p.8).
See more: bonahon-liu-quantum-teichmuller-representations, proof of Proposition 5, p.7. -/
def torusCover : CutBranchedCover torusR.dualGraph torusR.dualVertices :=
  sqCover continuous_torusS _ _ mem_B_iff mem_Γ_iff exists_approach

/-- The barycentre of the face `0` as a point of the ideal triangle. -/
def baryPt : Σ _ : puncturedTorus.Face, {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1} :=
  ⟨0, ibary⟩

/-- Separation against the unbranched cover `S × ℤ/2`: `τ` has a fixed point (over the
barycentre of the face `0`). -/
theorem t_sep_fixed : ∃ y, torusCover.inv y = y :=
  ⟨⟨(Quot.mk _ baryPt, 0), by
    show (0 : ℂ) ^ 2 = faceS 0 ibary.1.1
    have e : ibary.1.1 = fun _ => 1 / 3 := by funext k; fin_cases k <;> simp [ibary]
    rw [e]; apply Complex.ext <;> simp [polP, polQ]⟩,
    Subtype.ext (Prod.ext rfl (neg_zero))⟩

/-- Separation against the empty cover and against `τ = id`: `τ` moves some point (over the
midpoint of the side `0` of the face `0`, where `s = -1/4 ≠ 0`). -/
theorem t_sep_moves : ∃ y, torusCover.inv y ≠ y := by
  obtain ⟨x, hx⟩ : ∃ x : TorusX, torusS x ≠ 0 := by
    refine ⟨Quot.mk _ ⟨0, ipt (1 / 2) (1 / 2) 0 (by norm_num) (by norm_num) (by norm_num)⟩,
      fun h => ?_⟩
    have h' : faceS 0 ![1 / 2, 1 / 2, 0] = 0 := h
    have := congrArg Complex.re h'
    simp [polP] at this
    norm_num at this
  refine ⟨⟨(x, csqrt (torusS x)), csqrt_sq _⟩, fun h => ?_⟩
  have e : -csqrt (torusS x) = csqrt (torusS x) :=
    congrArg (fun z : sqCurve torusS => z.1.2) h
  have e2 := CharZero.neg_eq_self_iff.1 e
  apply hx; rw [← csqrt_sq (torusS x), e2]; ring

/-- The fixed point of `τ` over the barycentre of the face `f`. -/
def branchPt (f : Fin 2) : sqCurve torusS :=
  ⟨(Quot.mk _ ⟨f, ibary⟩, 0), by
    show (0 : ℂ) ^ 2 = faceS f ibary.1.1
    have e : ibary.1.1 = fun _ => 1 / 3 := by funext k; fin_cases k <;> simp [ibary]
    rw [e]; apply Complex.ext <;> simp [polP, polQ]⟩

/-- Separation, and the source's count of branch points in this example (Bonahon–Liu, proof of
Proposition 5, p.8, here with `g = p = 1`): `τ` fixes exactly two points of `Ŝ`, the lifts of
the two barycentres. -/
theorem t_sep_two_fixed : branchPt 0 ≠ branchPt 1 ∧ torusCover.inv (branchPt 0) = branchPt 0 ∧
    torusCover.inv (branchPt 1) = branchPt 1 ∧
      ∀ y, torusCover.inv y = y → y = branchPt 0 ∨ y = branchPt 1 := by
  have hfix : ∀ f, torusCover.inv (branchPt f) = branchPt f := fun f =>
    Subtype.ext (Prod.ext rfl neg_zero)
  refine ⟨fun h => ?_, hfix 0, hfix 1, fun y hy => ?_⟩
  · have h1 := congrArg (fun y : sqCurve torusS => y.1.1) h
    have h2 := Quot.eqvGen_exact h1
    have key := eqvGen_eq (fun z : Σ _ : puncturedTorus.Face,
        {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1} => z.2.1.1 = fun _ => 1 / 3) (by
      have hedge : ∀ (i : Fin 3) (t : unitInterval),
          ¬ (((triangleEdge i t).1 : Fin 3 → ℝ) = fun _ => 1 / 3) := fun i t hP => by
        have := congrFun hP (i + 2)
        fin_cases i <;> simp [triangleEdge] at this
      rintro x y ⟨f, g, i, j, t, -, -, -, hx, -, hy⟩
      exact ⟨fun hP => hedge i t (hx ▸ hP), fun hP => hedge j _ (hy ▸ hP)⟩) h2
      (Or.inl (by funext k; fin_cases k <;> simp [ibary]))
    exact absurd (congrArg Sigma.fst key) (by decide)
  · obtain ⟨z, hz, hzx⟩ := (torusCover.inv_eq_iff y).1 hy
    have hy2 : y.1.2 ^ 2 = torusS y.1.1 := y.2
    have hs0 : torusS y.1.1 = 0 := (mem_B_iff _).1 ⟨z, hz, hzx⟩
    have hw : y.1.2 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (hy2.trans hs0)
    have hzb : z.2 = ibary := by
      apply Subtype.ext; apply Subtype.ext
      rw [hz]; funext k; fin_cases k <;> simp [ibary]
    have hyx : y.1.1 = Quot.mk _ ⟨z.1, ibary⟩ := by
      have e : y.1.1 = torusR.toFun z := hzx.symm
      rw [e, ← hzb]; rfl
    have hf : ∀ f, z.1 = f → y = branchPt f := fun f hf =>
      Subtype.ext (Prod.ext (by rw [hyx, hf]; rfl) hw)
    rcases (by decide : ∀ f : Fin 2, f = 0 ∨ f = 1) z.1 with h | h
    · exact Or.inl (hf 0 h)
    · exact Or.inr (hf 1 h)

/-- The principal square root has nonnegative real part. -/
theorem csqrt_re_nonneg (z : ℂ) : 0 ≤ (csqrt z).re := by
  by_cases hz : z = 0
  · simp [csqrt, hz]
  rw [csqrt, Complex.cpow_def_of_ne_zero hz, Complex.exp_re]
  refine mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩)
  · have := Complex.neg_pi_lt_arg z
    have e : (Complex.log z * 2⁻¹).im = z.arg / 2 := by
      simp [Complex.mul_im, Complex.log_im, div_eq_mul_inv]
    rw [e]; linarith
  · have := Complex.arg_le_pi z
    have e : (Complex.log z * 2⁻¹).im = z.arg / 2 := by
      simp [Complex.mul_im, Complex.log_im, div_eq_mul_inv]
    rw [e]; linarith [Real.pi_pos]

/-- The spoke from the barycentre to the midpoint of the side `i`, inside an ideal triangle. -/
def spoke (i : Fin 3) : Set {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1} :=
  {x | x.1.1 ∈ segment ℝ (fun _ => (1 / 3 : ℝ))
    ((1 / 2 : ℝ) • (Pi.single i 1 + Pi.single (i + 1) 1))}

/-- Each spoke is compact (it stays away from the ideal vertices). -/
theorem isCompact_spoke (i : Fin 3) : IsCompact (spoke i) := by
  have hind : Topology.IsInducing
      (fun x : {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1} => x.1.1) :=
    Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal
  rw [hind.isCompact_iff]
  have e : (fun x : {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1} => x.1.1) '' spoke i =
      segment ℝ (fun _ => (1 / 3 : ℝ)) ((1 / 2 : ℝ) • (Pi.single i 1 + Pi.single (i + 1) 1)) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hy
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hy
      obtain rfl : a = 1 - b := by linarith
      refine ⟨⟨⟨_, ⟨fun k => ?_, ?_⟩⟩, fun k => ?_⟩, ⟨1 - b, b, ha, hb, hab, rfl⟩, rfl⟩
      · fin_cases i <;> fin_cases k <;> simp [Pi.single_apply] <;> nlinarith
      · rw [Fin.sum_univ_three]
        fin_cases i <;> simp [Pi.single_apply] <;> ring
      · fin_cases i <;> fin_cases k <;> simp [Pi.single_apply] <;> nlinarith
  rw [e, segment_eq_image]
  exact isCompact_Icc.image (((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const))

/-- The dual graph `Γ` of the punctured torus is compact, so `S ∖ Γ` is a neighbourhood of the
puncture. -/
theorem isCompact_dualGraph : IsCompact torusR.dualGraph := by
  have e : {x : Σ _ : puncturedTorus.Face, {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1} |
      ∃ i : Fin 3, x.2.1.1 ∈ segment ℝ (fun _ => 1 / 3)
        ((1 / 2 : ℝ) • (Pi.single i 1 + Pi.single (i + 1) 1))} =
      ⋃ f, ⋃ i, Sigma.mk f '' spoke i := by
    ext ⟨f, x⟩
    simp only [mem_setOf_eq, mem_iUnion, mem_image, spoke]
    constructor
    · rintro ⟨i, hi⟩; exact ⟨f, i, x, hi, rfl⟩
    · rintro ⟨g, i, y, hy, h⟩
      cases h; exact ⟨i, hy⟩
  show IsCompact (torusR.toFun '' _)
  rw [e]
  exact IsCompact.image (f := torusR.toFun) (isCompact_iUnion fun f => isCompact_iUnion fun i =>
    (isCompact_spoke i).image continuous_sigmaMk) torusR.toFun.continuous

/-- Off `Γ` the value of `s` lies in the slit plane. -/
theorem torusS_mem_slitPlane {x : TorusX} (hx : x ∈ torusR.dualGraphᶜ) :
    torusS x ∈ Complex.slitPlane :=
  not_not.1 ((mem_Γ_iff x).not.1 hx)

/-- Off `Γ` the principal root of `s` has positive real part. -/
theorem csqrt_re_pos {x : TorusX} (hx : x ∈ torusR.dualGraphᶜ) : 0 < (csqrt (torusS x)).re :=
  lt_of_le_of_ne (csqrt_re_nonneg _) (Ne.symm (re_ne_zero_of_sq_mem (by
    rw [csqrt_sq]; exact torusS_mem_slitPlane hx)))

/-- The trivialisation of `Ŝ` over `S ∖ Γ`: `(x, w) ↦ (x, Re w > 0)`, with inverse
`(x, b) ↦ (x, ±√s(x))`. -/
def trivOff : (sqProj torusS ⁻¹' torusR.dualGraphᶜ) ≃ₜ (torusR.dualGraphᶜ : Set TorusX) × Bool where
  toFun y := (⟨y.1.1.1, y.2⟩, decide (0 < y.1.1.2.re))
  invFun q := ⟨⟨(q.1.1, (if q.2 then 1 else -1) * csqrt (torusS q.1.1)), by
    show _ ^ 2 = _
    rw [mul_pow, csqrt_sq]; split_ifs <;> simp⟩, q.1.2⟩
  left_inv y := by
    have hw : y.1.1.2 ^ 2 = csqrt (torusS y.1.1.1) ^ 2 := by rw [csqrt_sq]; exact y.1.2
    have hr := csqrt_re_pos (x := y.1.1.1) y.2
    refine Subtype.ext (Subtype.ext (Prod.ext rfl ?_))
    change (if decide (0 < y.1.1.2.re) = true then (1 : ℂ) else -1) *
      csqrt (torusS y.1.1.1) = y.1.1.2
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hw with h | h
    · rw [h]; simp [hr]
    · have : ¬ 0 < (-csqrt (torusS y.1.1.1)).re := by simp only [Complex.neg_re]; linarith
      rw [h]; simp only [this, decide_false]; simp
  right_inv q := by
    have hr := csqrt_re_pos q.1.2
    obtain ⟨x, b⟩ := q
    cases b
    · simp [hr.le]
    · simp [hr]
  continuous_toFun := by
    refine (Continuous.subtype_mk ((continuous_fst.comp continuous_subtype_val).comp
      continuous_subtype_val) _).prodMk ?_
    have e : (fun y : sqProj torusS ⁻¹' torusR.dualGraphᶜ => decide (0 < y.1.1.2.re)) =
        (fun k : ZMod 2 => decide (k = 0)) ∘ sqSheet torusS torusR.dualGraph := by
      funext y; simp only [sqSheet, Function.comp]; split_ifs with h <;> simp [h]
    rw [e]
    exact ((isLocallyConstant_sqSheet mem_Γ_iff).comp _).continuous
  continuous_invFun := by
    have hc : ContinuousOn (fun x => csqrt (torusS x)) torusR.dualGraphᶜ := fun x hx =>
      ((continuousAt_cpow_const (torusS_mem_slitPlane hx)).comp
        continuous_torusS.continuousAt).continuousWithinAt
    have hb : Continuous fun q : (torusR.dualGraphᶜ : Set TorusX) × Bool =>
        (if q.2 then (1 : ℂ) else -1) :=
      (continuous_of_discreteTopology (f := fun b : Bool => if b then (1 : ℂ) else -1)).comp
        continuous_snd
    exact Continuous.subtype_mk (Continuous.subtype_mk ((continuous_subtype_val.comp
      continuous_fst).prodMk (hb.mul (hc.comp_continuous (continuous_subtype_val.comp
        continuous_fst) fun q => q.1.2))) _) _

/-- The open corner of an ideal triangle at the vertex `k`: the points whose largest coordinate is
`x_k` alone. -/
def corner (k : Fin 3) : Set {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1} :=
  {x | x.1.1 (k + 1) < x.1.1 k ∧ x.1.1 (k + 2) < x.1.1 k}

/-- Each corner is preconnected (it is convex). -/
theorem isPreconnected_corner (k : Fin 3) : IsPreconnected (corner k) := by
  have hind : Topology.IsInducing
      (fun x : {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1} => x.1.1) :=
    Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal
  rw [← hind.isPreconnected_image]
  have e : (fun x : {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1} => x.1.1) '' corner k =
      stdSimplex ℝ (Fin 3) ∩ {y | y (k + 1) - y k < 0} ∩ {y | y (k + 2) - y k < 0} ∩
        {y | y k < 1} := by
    ext y
    constructor
    · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
      have h0 := x.1.2.1
      have hs := x.1.2.2
      rw [Fin.sum_univ_three] at hs
      refine ⟨⟨⟨x.1.2, ?_⟩, ?_⟩, lt_of_le_of_ne ?_ (x.2 k)⟩
      · show x.1.1 (k + 1) - x.1.1 k < 0; linarith
      · show x.1.1 (k + 2) - x.1.1 k < 0; linarith
      · show x.1.1 k ≤ 1
        fin_cases k <;> simp <;> linarith [h0 0, h0 1, h0 2]
    · rintro ⟨⟨⟨hy, h1⟩, h2⟩, h3⟩
      simp only [mem_setOf_eq] at h1 h2 h3
      refine ⟨⟨⟨y, hy⟩, fun j => ?_⟩, ⟨?_, ?_⟩, rfl⟩
      rotate_left
      · show y (k + 1) < y k; linarith
      · show y (k + 2) < y k; linarith
      show y j ≠ 1
      have hk : ∀ j, j = k ∨ j = k + 1 ∨ j = k + 2 := by
        intro j; fin_cases k <;> fin_cases j <;> simp
      rcases hk j with rfl | rfl | rfl
      · exact h3.ne
      · exact ne_of_lt (by linarith)
      · exact ne_of_lt (by linarith)
  rw [e]
  have hl : ∀ a b : Fin 3, IsLinearMap ℝ fun y : Fin 3 → ℝ => y a - y b := fun a b =>
    ⟨fun _ _ => by simp; ring, fun _ _ => by simp; ring⟩
  refine Convex.isPreconnected (((convex_stdSimplex ℝ (Fin 3)).inter
    (convex_halfSpace_lt (hl _ _) 0)).inter (convex_halfSpace_lt (hl _ _) 0) |>.inter
    (convex_halfSpace_lt (f := fun y : Fin 3 → ℝ => y k) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 1))

/-- A point of the side `i` of an ideal triangle, away from the vertices. -/
def edgePt (i : Fin 3) (t : unitInterval) (h0 : 0 < (t : ℝ)) (h1 : (t : ℝ) < 1) :
    {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1} :=
  ⟨triangleEdge i t, fun j => by
    have ht0 : t ≠ 0 := fun h => by simp [h] at h0
    have ht1 : t ≠ 1 := fun h => by simp [h] at h1
    fin_cases i <;> fin_cases j <;> simp [triangleEdge, Pi.single_apply, ht0, ht1]⟩

/-- A point of the side `i` of the face `0` is glued to the point of the side `i` of the face
`1` at the reversed parameter. -/
theorem glue (i : Fin 3) (t : unitInterval) (h0 : 0 < (t : ℝ)) (h1 : (t : ℝ) < 1) :
    (Quot.mk _ ⟨0, edgePt i t h0 h1⟩ : TorusX) = Quot.mk _ ⟨1, edgePt i (unitInterval.symm t)
      (by rw [unitInterval.coe_symm_eq]; linarith) (by rw [unitInterval.coe_symm_eq]; linarith)⟩ :=
  Quot.sound ⟨0, 1, i, i, t, by simp, rfl, rfl, rfl, rfl, rfl⟩

/-- The image of the corner `k` of the face `f` in the torus. -/
def cornerIm (f : Fin 2) (k : Fin 3) : Set TorusX :=
  Quot.mk _ '' (Sigma.mk f '' corner k)

/-- Every corner image is preconnected. -/
theorem isPreconnected_cornerIm (f : Fin 2) (k : Fin 3) : IsPreconnected (cornerIm f k) := by
  unfold cornerIm
  refine ((isPreconnected_corner k).image _ ?_).image _ continuous_quot_mk.continuousOn
  exact continuous_sigmaMk.continuousOn

/-- The quarter point `1/4` of the unit interval. -/
def qtr : unitInterval := ⟨1 / 4, ⟨by norm_num, by norm_num⟩⟩

/-- The three-quarter point `3/4` of the unit interval. -/
def tqtr : unitInterval := ⟨3 / 4, ⟨by norm_num, by norm_num⟩⟩

/-- The corner `i` of the face `0` meets the corner `i + 1` of the face `1`. -/
theorem link1 (i : Fin 3) : (cornerIm 0 i ∩ cornerIm 1 (i + 1)).Nonempty := by
  refine ⟨Quot.mk _ ⟨0, edgePt i qtr (by norm_num [qtr]) (by norm_num [qtr])⟩,
    ⟨_, ⟨_, ?_, rfl⟩, rfl⟩, ?_⟩
  · fin_cases i <;> simp [corner, edgePt, triangleEdge, Pi.single_apply, qtr] <;> norm_num
  · rw [glue]
    refine ⟨_, ⟨_, ?_, rfl⟩, rfl⟩
    fin_cases i <;> simp [corner, edgePt, triangleEdge, Pi.single_apply, qtr,
      unitInterval.coe_symm_eq] <;> norm_num

/-- The corner `i + 1` of the face `0` meets the corner `i` of the face `1`. -/
theorem link2 (i : Fin 3) : (cornerIm 0 (i + 1) ∩ cornerIm 1 i).Nonempty := by
  refine ⟨Quot.mk _ ⟨0, edgePt i tqtr (by norm_num [tqtr]) (by norm_num [tqtr])⟩,
    ⟨_, ⟨_, ?_, rfl⟩, rfl⟩, ?_⟩
  · fin_cases i <;> simp [corner, edgePt, triangleEdge, Pi.single_apply, tqtr] <;> norm_num
  · rw [glue]
    refine ⟨_, ⟨_, ?_, rfl⟩, rfl⟩
    fin_cases i <;> simp [corner, edgePt, triangleEdge, Pi.single_apply, tqtr,
      unitInterval.coe_symm_eq] <;> norm_num

/-- Two equal largest coordinates put a point of `Δ²` on `Γ`: `Q = 0` and `P ≤ 0`. -/
theorem pair_Γ (y : Fin 3 → ℝ) (hs : y 0 + y 1 + y 2 = 1) (i : Fin 3) (e : y i = y (i + 1))
    (hle : y (i + 2) ≤ y i) : polQ y = 0 ∧ polP y ≤ 0 := by
  fin_cases i <;> simp at e hle
  · have e2 : y 2 = 1 - 2 * y 0 := by linarith
    refine ⟨by simp [polQ, e], ?_⟩
    simp only [polP, ← e, e2]
    nlinarith [mul_nonneg (sq_nonneg (3 * y 0 - 1)) (by linarith : (0 : ℝ) ≤ 3 * y 0 - 1)]
  · have e2 : y 0 = 1 - 2 * y 1 := by linarith
    refine ⟨by simp [polQ, e], ?_⟩
    simp only [polP, ← e, e2]
    nlinarith [mul_nonneg (sq_nonneg (3 * y 1 - 1)) (by linarith : (0 : ℝ) ≤ 3 * y 1 - 1)]
  · have e2 : y 1 = 1 - 2 * y 2 := by linarith
    refine ⟨by simp [polQ, e], ?_⟩
    simp only [polP, e, e2]
    nlinarith [mul_nonneg (sq_nonneg (3 * y 0 - 1)) (by linarith : (0 : ℝ) ≤ 3 * y 0 - 1)]

/-- On `Δ²`, a point is off `Γ` exactly when its largest coordinate is attained once. -/
theorem not_Γ_iff (y : Fin 3 → ℝ) (hs : y 0 + y 1 + y 2 = 1) :
    ¬ (polQ y = 0 ∧ polP y ≤ 0) ↔ ∃ k : Fin 3, y (k + 1) < y k ∧ y (k + 2) < y k := by
  constructor
  · intro h
    by_contra hk
    push_neg at hk
    have h0 := hk 0; have h1 := hk 1; have h2 := hk 2
    simp at h0 h1 h2
    apply h
    by_cases a : y 1 < y 0 <;> by_cases b : y 2 < y 1 <;> by_cases c : y 0 < y 2 <;>
      first
      | exact pair_Γ y hs 0 (show y 0 = y 1 by linarith [h0 a, h1 b, h2 c])
          (show y 2 ≤ y 0 by linarith)
      | exact pair_Γ y hs 0 (show y 0 = y 1 by linarith) (show y 2 ≤ y 0 by linarith)
      | exact pair_Γ y hs 1 (show y 1 = y 2 by linarith) (show y 0 ≤ y 1 by linarith)
      | exact pair_Γ y hs 2 (show y 2 = y 0 by linarith) (show y 1 ≤ y 2 by linarith)
      | (have := h0 a; have := h1 b; have := h2 c; linarith)
      | (have := h0 a; exact pair_Γ y hs 2 (show y 2 = y 0 by linarith)
          (show y 1 ≤ y 2 by linarith))
      | (have := h1 b; exact pair_Γ y hs 0 (show y 0 = y 1 by linarith)
          (show y 2 ≤ y 0 by linarith))
      | (have := h2 c; exact pair_Γ y hs 1 (show y 1 = y 2 by linarith)
          (show y 0 ≤ y 1 by linarith))
      | (have := h0 a; have := h1 b; exact pair_Γ y hs 2 (show y 2 = y 0 by linarith)
          (show y 1 ≤ y 2 by linarith))
      | (have := h1 b; have := h2 c; exact pair_Γ y hs 0 (show y 0 = y 1 by linarith)
          (show y 2 ≤ y 0 by linarith))
      | (have := h0 a; have := h2 c; exact pair_Γ y hs 1 (show y 1 = y 2 by linarith)
          (show y 0 ≤ y 1 by linarith))
  · rintro ⟨k, h1, h2⟩ ⟨hQ, hP⟩
    obtain ⟨i, hi, hc⟩ := cube_eq_of y hs hQ
    have hb : 0 ≤ 3 * y i - 1 :=
      (Odd.pow_nonneg_iff (n := 3) (by decide)).1 (by linarith)
    fin_cases i <;> fin_cases k <;> simp at hi hb h1 h2 <;> linarith

/-- A point of an ideal face is off `Γ` exactly when it lies in one of the three corners. -/
theorem not_mem_Γ_iff_corner (z : Σ _ : puncturedTorus.Face,
    {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1}) :
    (Quot.mk _ z : TorusX) ∉ torusR.dualGraph ↔ ∃ k, z.2 ∈ corner k := by
  rw [mem_Γ_iff, not_not, Complex.mem_slitPlane_iff]
  change 0 < (faceS z.1 z.2.1.1).re ∨ (faceS z.1 z.2.1.1).im ≠ 0 ↔ _
  rw [faceS_re, faceS_im]
  refine Iff.trans ?_ (not_Γ_iff _ (sum_eq z))
  simp only [ne_eq, mul_eq_zero, sgn_ne, false_or, not_and_or, not_le]
  exact or_comm

/-- `S ∖ Γ` is the union of the six corners of the two faces. -/
theorem compl_Γ_eq : torusR.dualGraphᶜ = ⋃ f, ⋃ k, cornerIm f k := by
  ext x
  induction x using Quot.ind with
  | mk z =>
    rw [mem_compl_iff, not_mem_Γ_iff_corner, mem_iUnion₂]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨z.1, k, ⟨z.1, z.2⟩, ⟨z.2, hk, rfl⟩, rfl⟩
    · rintro ⟨f, k, w, ⟨v, hv, rfl⟩, hw⟩
      have h := (not_mem_Γ_iff_corner ⟨f, v⟩).2 ⟨k, hv⟩
      rw [hw] at h
      exact (not_mem_Γ_iff_corner z).1 h

/-- `S ∖ Γ` is preconnected: the six corners form a cycle around the puncture. -/
theorem isPreconnected_compl_Γ : IsPreconnected torusR.dualGraphᶜ := by
  have e : torusR.dualGraphᶜ = cornerIm 0 0 ∪ cornerIm 1 1 ∪ cornerIm 0 2 ∪ cornerIm 1 0 ∪
      cornerIm 0 1 ∪ cornerIm 1 2 := by
    rw [compl_Γ_eq]
    ext x
    simp only [mem_iUnion, mem_union, Fin.exists_fin_succ]
    simp only [Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, IsEmpty.exists_iff,
      or_false]
    tauto
  rw [e]
  have p := isPreconnected_cornerIm
  obtain ⟨x1, a1, b1⟩ := link1 0
  obtain ⟨x2, a2, b2⟩ := link2 1
  obtain ⟨x3, a3, b3⟩ := link1 2
  obtain ⟨x4, a4, b4⟩ := link2 0
  obtain ⟨x5, a5, b5⟩ := link1 1
  refine ((((p 0 0).union' ⟨x1, a1, b1⟩ (p 1 1)).union' ⟨x2, Or.inr b2, a2⟩ (p 0 2)).union'
    ⟨x3, Or.inr a3, b3⟩ (p 1 0) |>.union' ⟨x4, Or.inr b4, a4⟩ (p 0 1)).union'
    ⟨x5, Or.inr a5, b5⟩ (p 1 2)

/-- The projection `p : Ŝ → S` is proper: it is closed, with fibres of at most two points. -/
theorem isProperMap_proj : IsProperMap torusCover.proj := by
  refine isProperMap_iff_isClosedMap_and_compact_fibers.2
    ⟨torusCover.proj.continuous, torusCover.isClosedMap, fun x => ?_⟩
  obtain ⟨y0, rfl⟩ := torusCover.surjective x
  refine ((Set.toFinite {y0, torusCover.inv y0}).subset fun y hy => ?_).isCompact
  rcases torusCover.fiber y0 y (Set.mem_singleton_iff.1 hy).symm with h | h
  · exact Or.inl h
  · exact Or.inr h

/-- The part `p⁻¹(Γ)` of `Ŝ` over the dual graph is compact. -/
theorem isCompact_preimage_Γ : IsCompact (torusCover.proj ⁻¹' torusR.dualGraph) :=
  isProperMap_proj.isCompact_preimage isCompact_dualGraph

/-- The copy `b` of `S ∖ Γ` in `Ŝ` under the trivialisation `trivOff`. -/
def copy (b : Bool) : Set torusCover.Cover :=
  range fun x : (torusR.dualGraphᶜ : Set TorusX) => (trivOff.symm (x, b)).1

/-- Each copy of `S ∖ Γ` is preconnected. -/
theorem isPreconnected_copy (b : Bool) : IsPreconnected (copy b) := by
  have := Subtype.preconnectedSpace isPreconnected_compl_Γ
  have hc : Continuous fun x : (torusR.dualGraphᶜ : Set TorusX) =>
      ((trivOff.symm (x, b)).1 : sqCurve torusS) :=
    continuous_subtype_val.comp (trivOff.symm.continuous.comp
      (continuous_id.prodMk continuous_const))
  exact isPreconnected_range hc

/-- A point of `Ŝ` off `p⁻¹(Γ)` lies in the copy named by `trivOff`. -/
theorem mem_copy (z : sqProj torusS ⁻¹' torusR.dualGraphᶜ) : z.1 ∈ copy (trivOff z).2 :=
  ⟨(trivOff z).1, congrArg Subtype.val (trivOff.symm_apply_apply z)⟩

/-- Every point of `p⁻¹(Γ)` is in the closure of both copies of `S ∖ Γ`. -/
theorem mem_closure_copy (y : torusCover.Cover) (hy : torusCover.proj y ∈ torusR.dualGraph)
    (b : Bool) : y ∈ closure (copy b) := by
  refine closure_mono ?_ (torusCover.mem_closure y hy (if b then 0 else 1))
  rintro _ ⟨z, hz, rfl⟩
  have h := mem_copy z
  have e : (trivOff z).2 = b := by
    change decide (0 < z.1.1.2.re) = b
    have hz' : sqSheet torusS torusR.dualGraph z = if b then 0 else 1 := hz
    simp only [sqSheet] at hz'
    cases b <;> by_cases h0 : 0 < z.1.1.2.re <;> simp [h0] at hz' ⊢
  rwa [e] at h

/-- `Ŝ` is connected: it is made of two copies of `S ∖ Γ`, which meet along `p⁻¹(Γ)`. -/
theorem connectedSpace_cover : ConnectedSpace torusCover.Cover := by
  obtain ⟨y0, hx⟩ : ∃ y : torusCover.Cover, torusCover.proj y ∈ torusR.dualGraph := by
    refine ⟨branchPt 0, (mem_Γ_iff _).2 fun hm => ?_⟩
    have h : (0 : ℂ) ^ 2 = torusS (branchPt 0).1.1 := (branchPt 0).2
    exact Complex.slitPlane_ne_zero hm (h.symm.trans (zero_pow two_ne_zero))
  have hu : (univ : Set torusCover.Cover) = closure (copy true) ∪ closure (copy false) := by
    refine (eq_univ_of_forall fun y => ?_).symm
    by_cases hy : torusCover.proj y ∈ torusR.dualGraph
    · exact Or.inl (mem_closure_copy y hy true)
    · have h := mem_copy ⟨y, hy⟩
      cases hb : (trivOff ⟨y, hy⟩).2 <;> rw [hb] at h
      · exact Or.inr (subset_closure h)
      · exact Or.inl (subset_closure h)
  refine connectedSpace_iff_univ.2 ⟨⟨y0, trivial⟩, ?_⟩
  rw [hu]
  exact IsPreconnected.union y0 (mem_closure_copy _ hx true) (mem_closure_copy _ hx false)
    (isPreconnected_copy true).closure (isPreconnected_copy false).closure

/-- The sum of the squares of the barycentric coordinates, which descends to `S` since the
gluing maps only permute coordinates. -/
def torusQ : TorusX → ℝ := Quot.lift (fun z => ∑ k, z.2.1.1 k ^ 2) (by
  rintro a b ⟨f, g, i, j, t, hne, hs, hf, ha, hg, hb⟩
  change i = j at hs
  subst hs
  show ∑ k, a.2.1.1 k ^ 2 = ∑ k, b.2.1.1 k ^ 2
  rw [ha, hb]
  fin_cases i <;>
    simp [Fin.sum_univ_three, triangleEdge, Pi.single_apply, unitInterval.coe_symm_eq] <;> ring)

/-- The sum of squares is continuous on `S`. -/
theorem continuous_torusQ : Continuous torusQ :=
  continuous_quot_lift _ (continuous_sigma fun _ => continuous_finsetSum _ fun k _ =>
    ((continuous_apply k).comp (continuous_subtype_val.comp continuous_subtype_val)).pow 2)

/-- On `S` the sum of squares stays below `1`: no point of `S` is a vertex of a face. -/
theorem torusQ_lt_one (x : TorusX) : torusQ x < 1 := by
  induction x using Quot.ind with
  | mk z =>
  obtain ⟨f, ⟨y, hy⟩, hne⟩ := z
  show ∑ k, y k ^ 2 < 1
  have h0 := hy.1; have hs := hy.2
  rw [Fin.sum_univ_three] at hs ⊢
  have a0 := h0 0; have a1 := h0 1; have a2 := h0 2
  have b0 : y 0 < 1 := lt_of_le_of_ne (by linarith) (hne 0)
  have b1 : y 1 < 1 := lt_of_le_of_ne (by linarith) (hne 1)
  have b2 : y 2 < 1 := lt_of_le_of_ne (by linarith) (hne 2)
  rcases a0.eq_or_lt with e | p0
  · have p1 : 0 < y 1 := by linarith
    have p2 : 0 < y 2 := by linarith
    nlinarith [mul_pos p1 p2]
  · have p12 : 0 < y 1 + y 2 := by linarith
    nlinarith [mul_pos p0 p12, mul_nonneg a1 a2]

/-- `S` is not compact: near a vertex of a face the sum of squares approaches `1`. -/
theorem not_compactSpace_torusX : ¬ CompactSpace TorusX := by
  intro hc
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMaxOn ⟨Quot.mk _ baryPt, mem_univ _⟩
    continuous_torusQ.continuousOn
  obtain ⟨z, rfl⟩ := Quot.exists_rep x₀
  have hM0 : 0 ≤ torusQ (Quot.mk _ z) := Finset.sum_nonneg fun k _ => sq_nonneg (z.2.1.1 k)
  set M := torusQ (Quot.mk _ z)
  have hM : M < 1 := torusQ_lt_one _
  let t : unitInterval := ⟨(1 - M) / 4, ⟨by linarith, by linarith⟩⟩
  have ht0 : 0 < (t : ℝ) := by show 0 < (1 - M) / 4; linarith
  have ht1 : (t : ℝ) < 1 := by show (1 - M) / 4 < 1; linarith
  have h := hx₀ (mem_univ (Quot.mk _ ⟨0, edgePt 0 t ht0 ht1⟩ : TorusX))
  change ∑ k, (triangleEdge 0 t : Fin 3 → ℝ) k ^ 2 ≤ M at h
  change ∑ k, (((1 - (t : ℝ)) • Pi.single (0 : Fin 3) (1 : ℝ) +
    (t : ℝ) • Pi.single ((0 : Fin 3) + 1) (1 : ℝ) : Fin 3 → ℝ) k) ^ 2 ≤ M at h
  simp [Fin.sum_univ_three, Pi.single_apply] at h
  have tv : (t : ℝ) = (1 - M) / 4 := rfl
  nlinarith

/-- Neither copy of `S ∖ Γ` has compact closure in `Ŝ`: its image under `p` is `S ∖ Γ`, and
`Γ` is compact while `S` is not. -/
theorem not_isCompact_closure_copy (b : Bool) : ¬ IsCompact (closure (copy b)) := by
  intro hc
  apply not_compactSpace_torusX
  refine ⟨?_⟩
  have himg : IsCompact (torusCover.proj '' closure (copy b)) :=
    hc.image torusCover.proj.continuous
  refine (isCompact_dualGraph.union himg).of_isClosed_subset isClosed_univ fun x _ => ?_
  by_cases hx : x ∈ torusR.dualGraph
  · exact Or.inl hx
  · refine Or.inr ⟨(trivOff.symm (⟨x, hx⟩, b)).1, subset_closure ⟨⟨x, hx⟩, rfl⟩, ?_⟩
    have := congrArg (fun q => (q.1 : TorusX)) (trivOff.apply_symm_apply (⟨x, hx⟩, b))
    exact this

/-- The source's first statement about `p : Ŝ → S` beyond its construction, in this example
(Bonahon–Liu, proof of Proposition 5, p.8): `Γ` is compact and `S ∖ Γ`
is connected, so `S ∖ Γ` is a connected neighbourhood of the single puncture of the torus;
`S` is not compact; `Ŝ` is connected and `p⁻¹(Γ)` is compact, so the two copies below are the
two sides of one connected space away from a compact set; neither copy has compact closure in
`Ŝ`, so the two copies are two ends of `Ŝ`; and over `S ∖ Γ` the cover `Ŝ` is the trivial double
cover `(S ∖ Γ) × Bool`, compatibly with `p`, with `τ` exchanging the two copies, and with the
two copies the sheets of `Ŝ`. -/
theorem t_first_trivial_near_puncture : IsCompact torusR.dualGraph ∧
    IsPreconnected torusR.dualGraphᶜ ∧ ¬ CompactSpace TorusX ∧ ConnectedSpace torusCover.Cover ∧
    IsCompact (torusCover.proj ⁻¹' torusR.dualGraph) ∧ (∀ b, ¬ IsCompact (closure (copy b))) ∧
    ∃ e : (torusCover.proj ⁻¹' torusR.dualGraphᶜ) ≃ₜ (torusR.dualGraphᶜ : Set TorusX) × Bool,
      (∀ y, ((e y).1 : TorusX) = torusCover.proj y) ∧
      (∀ y : torusCover.proj ⁻¹' torusR.dualGraphᶜ, (e ⟨torusCover.inv y.1, by
        rw [mem_preimage, torusCover.proj_inv]; exact y.2⟩).2 = !(e y).2) ∧
      ∀ y, torusCover.sheet y = if (e y).2 then 0 else 1 := by
  refine ⟨isCompact_dualGraph, isPreconnected_compl_Γ, not_compactSpace_torusX,
    connectedSpace_cover, isCompact_preimage_Γ, not_isCompact_closure_copy, trivOff, fun _ => rfl,
    fun y => ?_,
    fun y => ?_⟩
  · have h := re_ne_zero_of_not_mem mem_Γ_iff y
    change decide (0 < (-y.1.1.2).re) = !decide (0 < y.1.1.2.re)
    rw [Complex.neg_re]
    rcases h.lt_or_gt with h | h
    · rw [decide_eq_true (by linarith : 0 < -y.1.1.2.re), decide_eq_false (by linarith)]; rfl
    · rw [decide_eq_false (by linarith : ¬ 0 < -y.1.1.2.re), decide_eq_true h]; rfl
  · change sqSheet torusS torusR.dualGraph y = if decide (0 < y.1.1.2.re) then 0 else 1
    by_cases h : 0 < y.1.1.2.re <;> simp [sqSheet, h]

/-- The punctured torus has a branched double cover whose covering involution fixes a point:
the cover is really branched. -/
theorem t_exists_fixed : ∃ D : CutBranchedCover torusR.dualGraph torusR.dualVertices, ∃ y, D.inv y = y :=
  ⟨torusCover, t_sep_fixed⟩

/-- With an empty branch locus the involution of a double cover over the dual graph of the
punctured torus is free: no such cover has a fixed point. -/
theorem t_unbranched_free :
    ¬ ∃ D : CutBranchedCover torusR.dualGraph ∅, ∃ y, D.inv y = y :=
  fun ⟨D, y, h⟩ => (D.inv_eq_iff y).1 h

/-- The punctured torus has a branched double cover whose covering involution moves a point
over the dual graph (over the midpoint of an edge of the triangulation): the cover is not
branched along the whole graph. -/
theorem t_exists_moved_over_graph :
    ∃ D : CutBranchedCover torusR.dualGraph torusR.dualVertices, ∃ y, D.proj y ∈ torusR.dualGraph ∧ D.inv y ≠ y := by
  obtain ⟨x, hx⟩ : ∃ x : TorusX, torusS x = -(1 / 4 : ℂ) := by
    refine ⟨Quot.mk _ ⟨0, ipt (1 / 2) (1 / 2) 0 (by norm_num) (by norm_num) (by norm_num)⟩, ?_⟩
    show faceS 0 ![1 / 2, 1 / 2, 0] = -(1 / 4 : ℂ)
    apply Complex.ext <;> simp [faceS, polP, polQ]
    norm_num
  refine ⟨torusCover, ⟨(x, csqrt (torusS x)), csqrt_sq _⟩, ?_, fun h => ?_⟩
  · show x ∈ torusR.dualGraph
    rw [mem_Γ_iff, hx]
    simp [Complex.slitPlane]
  · have e : -csqrt (torusS x) = csqrt (torusS x) :=
      congrArg (fun z : sqCurve torusS => z.1.2) h
    have e2 := CharZero.neg_eq_self_iff.1 e
    have h0 : torusS x = 0 := by rw [← csqrt_sq (torusS x), e2]; ring
    rw [hx] at h0
    norm_num at h0

/-- Branched along the whole dual graph, the involution of a double cover of the punctured
torus fixes every point over the graph: no such cover moves a point over it. -/
theorem t_branched_along_graph_fixed :
    ¬ ∃ D : CutBranchedCover torusR.dualGraph torusR.dualGraph,
      ∃ y, D.proj y ∈ torusR.dualGraph ∧ D.inv y ≠ y :=
  fun ⟨D, y, hy, h⟩ => h ((D.inv_eq_iff y).2 hy)

end BonahonTriangulationRouteModels

namespace BonahonTriangulationSanity

open Set unitInterval CombinatorialTriangulation

/-- The point `p₀ v_m + p₁ v_{m+1} + p₂ c` of `Δ²` (`c` the barycentre). -/
def subAff (m : Fin 3) (p : stdSimplex ℝ (Fin 3)) : Fin 3 → ℝ :=
  p.1 0 • (Pi.single m 1 : Fin 3 → ℝ) + p.1 1 • (Pi.single (m + 1) 1 : Fin 3 → ℝ) +
    (p.1 2 / 3) • (fun _ => 1 : Fin 3 → ℝ)

theorem subAff_zero (m : Fin 3) (p : stdSimplex ℝ (Fin 3)) :
    subAff m p m = p.1 0 + p.1 2 / 3 := by
  fin_cases m <;> simp only [subAff, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Fin.reduceAdd, Fin.reduceEq, zero_add, add_zero, Pi.add_apply, Pi.smul_apply,
    Pi.single_eq_same, Pi.single_eq_of_ne, smul_eq_mul, mul_one, mul_zero, ne_eq, zero_ne_one,
    not_false_eq_true]

theorem subAff_one (m : Fin 3) (p : stdSimplex ℝ (Fin 3)) :
    subAff m p (m + 1) = p.1 1 + p.1 2 / 3 := by
  fin_cases m <;> simp only [subAff, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Fin.reduceAdd, Fin.reduceEq, zero_add, Pi.add_apply, Pi.smul_apply,
    Pi.single_eq_same, Pi.single_eq_of_ne, smul_eq_mul, mul_one, mul_zero, ne_eq,
    one_ne_zero, not_false_eq_true]

theorem subAff_two (m : Fin 3) (p : stdSimplex ℝ (Fin 3)) :
    subAff m p (m + 2) = p.1 2 / 3 := by
  fin_cases m <;> simp only [subAff, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Fin.reduceAdd, Fin.reduceEq, zero_add, add_zero, Pi.add_apply, Pi.smul_apply,
    Pi.single_eq_of_ne, smul_eq_mul, mul_zero, mul_one, ne_eq, zero_ne_one, one_ne_zero,
    not_false_eq_true]

theorem continuous_subAff (m : Fin 3) : Continuous (subAff m) :=
  ((((continuous_apply 0).comp continuous_subtype_val).smul continuous_const).add
    (((continuous_apply 1).comp continuous_subtype_val).smul continuous_const)).add
    ((((continuous_apply 2).comp continuous_subtype_val).div_const 3).smul continuous_const)

theorem stdSimplex_sum (p : stdSimplex ℝ (Fin 3)) : p.1 0 + p.1 1 + p.1 2 = 1 := by
  have h := p.2.2
  rwa [Fin.sum_univ_three] at h

theorem subAff_mem (m : Fin 3) (p : stdSimplex ℝ (Fin 3)) : subAff m p ∈ stdSimplex ℝ (Fin 3) := by
  have h0 := p.2.1 0
  have h1 := p.2.1 1
  have h2 := p.2.1 2
  have hs := stdSimplex_sum p
  refine ⟨fun j => ?_, ?_⟩
  · fin_cases m <;> fin_cases j <;> simp only [subAff, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.reduceAdd, Fin.reduceEq, zero_add, add_zero, Pi.add_apply,
      Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_of_ne, smul_eq_mul, mul_one, mul_zero, ne_eq,
      zero_ne_one, one_ne_zero, not_false_eq_true] <;> linarith
  · fin_cases m <;> simp only [subAff, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.reduceAdd, Fin.reduceEq, zero_add, add_zero, Pi.add_apply, Pi.smul_apply,
      Pi.single_eq_same, Pi.single_eq_of_ne, smul_eq_mul, mul_one, mul_zero, ne_eq, zero_ne_one,
      one_ne_zero, not_false_eq_true, Fin.sum_univ_three] <;> linarith

theorem fin3_add_two (m : Fin 3) : m + 1 + 2 = m := by
  fin_cases m <;> rfl

theorem fin3_add_one_add_one (m : Fin 3) : m + 1 + 1 = m + 2 := by
  fin_cases m <;> rfl

theorem subAff_injective (m : Fin 3) {p q : stdSimplex ℝ (Fin 3)} (h : subAff m p = subAff m q) :
    p = q := by
  have e0 := congrFun h m
  have e1 := congrFun h (m + 1)
  have e2 := congrFun h (m + 2)
  rw [subAff_zero, subAff_zero] at e0
  rw [subAff_one, subAff_one] at e1
  rw [subAff_two, subAff_two] at e2
  apply Subtype.ext
  funext j
  fin_cases j
  · show p.1 0 = q.1 0
    linarith
  · show p.1 1 = q.1 1
    linarith
  · show p.1 2 = q.1 2
    linarith

/-- Two points of adjacent new triangles with one image lie on their common spoke. -/
theorem subAff_adj (m : Fin 3) {p q : stdSimplex ℝ (Fin 3)} (h : subAff m p = subAff (m + 1) q) :
    ∃ t : I, p = triangleEdge 1 t ∧ q = triangleEdge 2 (σ t) := by
  have e0 := congrFun h m
  have e1 := congrFun h (m + 1)
  have e2 := congrFun h (m + 2)
  have a0 : subAff (m + 1) q m = q.1 2 / 3 := by
    have := subAff_two (m + 1) q
    rwa [fin3_add_two] at this
  have a2 : subAff (m + 1) q (m + 2) = q.1 1 + q.1 2 / 3 := by
    have := subAff_one (m + 1) q
    rwa [fin3_add_one_add_one] at this
  rw [subAff_zero, a0] at e0
  rw [subAff_one, subAff_zero] at e1
  rw [subAff_two, a2] at e2
  have hp0 := p.2.1 0
  have hp1 := p.2.1 1
  have hp2 := p.2.1 2
  have hq0 := q.2.1 0
  have hq1 := q.2.1 1
  have hq2 := q.2.1 2
  have hp := stdSimplex_sum p
  have hq := stdSimplex_sum q
  refine ⟨⟨p.1 2, hp2, by linarith⟩, ?_, ?_⟩
  · apply Subtype.ext
    rw [triangleEdge_apply]
    funext j
    fin_cases j <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.reduceAdd, Fin.reduceEq, zero_add, add_zero, Pi.add_apply, Pi.smul_apply,
      Pi.single_eq_same, Pi.single_eq_of_ne, smul_eq_mul, mul_one, mul_zero, ne_eq, zero_ne_one,
      not_false_eq_true] <;> linarith
  · apply Subtype.ext
    rw [triangleEdge_apply]
    funext j
    fin_cases j <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.reduceAdd, Fin.reduceEq, zero_add, add_zero, Pi.add_apply, Pi.smul_apply,
      Pi.single_eq_same, Pi.single_eq_of_ne, smul_eq_mul, mul_one, mul_zero, ne_eq, one_ne_zero,
      not_false_eq_true, coe_symm_eq, sub_sub_cancel] <;> linarith

theorem subAff_triangleEdge_one (m : Fin 3) (t : I) :
    subAff m (triangleEdge 1 t) = subAff (m + 1) (triangleEdge 2 (σ t)) := by
  funext j
  simp only [subAff, triangleEdge_apply, coe_symm_eq]
  fin_cases m <;> fin_cases j <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk, Fin.reduceAdd, Fin.reduceEq, zero_add, add_zero, Pi.add_apply, Pi.smul_apply,
    Pi.single_eq_same, Pi.single_eq_of_ne, smul_eq_mul, mul_one, mul_zero, ne_eq, zero_ne_one,
    one_ne_zero, not_false_eq_true, zero_smul, sub_sub_cancel]

theorem subAff_triangleEdge_zero (m : Fin 3) (t : I) :
    subAff m (triangleEdge 0 t) = (triangleEdge m t).1 := by
  funext j
  simp only [subAff, triangleEdge_apply]
  fin_cases m <;> fin_cases j <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk, Fin.reduceAdd, Fin.reduceEq, zero_add, add_zero, Pi.add_apply, Pi.smul_apply,
    Pi.single_eq_same, Pi.single_eq_of_ne, smul_eq_mul, mul_one, mul_zero, ne_eq, zero_ne_one,
    one_ne_zero, not_false_eq_true, zero_div, zero_smul, Pi.zero_apply]

theorem exists_min_coord (y : Fin 3 → ℝ) :
    ∃ m : Fin 3, y (m + 2) ≤ y m ∧ y (m + 2) ≤ y (m + 1) := by
  rcases le_total (y 0) (y 1) with h01 | h01 <;> rcases le_total (y 0) (y 2) with h02 | h02 <;>
    rcases le_total (y 1) (y 2) with h12 | h12
  all_goals first
    | (refine ⟨1, ?_, ?_⟩ <;> simp only [show (1 : Fin 3) + 2 = 0 from rfl,
        show (1 : Fin 3) + 1 = 2 from rfl] <;> linarith)
    | (refine ⟨2, ?_, ?_⟩ <;> simp only [show (2 : Fin 3) + 2 = 1 from rfl,
        show (2 : Fin 3) + 1 = 0 from rfl] <;> linarith)
    | (refine ⟨0, ?_, ?_⟩ <;> simp only [show (0 : Fin 3) + 2 = 2 from rfl,
        show (0 : Fin 3) + 1 = 1 from rfl] <;> linarith)

theorem exists_subAff_eq (y : stdSimplex ℝ (Fin 3)) : ∃ m p, subAff m p = y.1 := by
  obtain ⟨m, hm0, hm1⟩ := exists_min_coord y.1
  have hs : y.1 m + y.1 (m + 1) + y.1 (m + 2) = 1 := by
    have h := y.2.2
    rw [Fin.sum_univ_three] at h
    fin_cases m <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.reduceAdd, zero_add] at h ⊢ <;> linarith
  have h2 := y.2.1 (m + 2)
  refine ⟨m, ⟨![y.1 m - y.1 (m + 2), y.1 (m + 1) - y.1 (m + 2), 3 * y.1 (m + 2)],
    fun j => by
      fin_cases j <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_nonneg, Nat.ofNat_pos,
        mul_nonneg_iff_of_pos_left] <;> linarith,
    by
      simp only [Fin.isValue, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      linarith⟩, ?_⟩
  funext j
  simp only [subAff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  fin_cases m <;> fin_cases j <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk, Fin.reduceAdd, Fin.reduceEq, zero_add, add_zero, Pi.add_apply, Pi.smul_apply,
    Pi.single_eq_same, Pi.single_eq_of_ne, smul_eq_mul, mul_one, mul_zero, ne_eq, zero_ne_one,
    one_ne_zero, not_false_eq_true, OfNat.ofNat_ne_zero, mul_div_cancel_left₀, sub_add_cancel]

theorem fin3_cases (k l : Fin 3) : l = k ∨ l = k + 1 ∨ k = l + 1 := by
  revert k l
  decide

theorem fin3_glue_cases : ∀ k l i j : Fin 3, ¬(k = l ∧ i = j) →
    ((if i = 0 then .inl k else .inr (k - i) : Fin 3 ⊕ Fin 3) =
      if j = 0 then .inl l else .inr (l - j)) →
    (i = 1 ∧ j = 2 ∧ l = k + 1) ∨ (i = 2 ∧ j = 1 ∧ k = l + 1) := by
  decide

/-- The gluing map of the subdivided `oneTriangle`: the new face `k` goes affinely onto the
triangle `v_{k+r} v_{k+r+1} c` of `Δ²`. -/
def subFun (r : Fin 3) (x : Σ _ : (oneTriangle.subdivide ()).Face, stdSimplex ℝ (Fin 3)) :
    stdSimplex ℝ (Fin 3) :=
  ⟨subAff (Sum.elim (fun _ => 0) (fun k => k + r) x.1) x.2, subAff_mem _ _⟩

theorem continuous_subFun (r : Fin 3) : Continuous (subFun r) :=
  continuous_sigma fun a =>
    (continuous_subAff (Sum.elim (fun _ => 0) (fun k => k + r) a)).subtype_mk (subAff_mem _)

theorem subdivide_oneTriangle_side_one (k : Fin 3) :
    (oneTriangle.subdivide ()).side (.inr k) 1 =
      (oneTriangle.subdivide ()).side (.inr (k + 1)) 2 := by
  rw [subdivide_side_inr _ _ _ _ (by decide), subdivide_side_inr _ _ _ _ (by decide)]
  congr 1
  revert k
  decide

theorem subFun_rel (r k : Fin 3) (p q : stdSimplex ℝ (Fin 3))
    (h : subAff (k + r) p = subAff (k + 1 + r) q) :
    Relation.EqvGen (fun x y => ∃ f g i j t, (f, i) ≠ (g, j) ∧
      (oneTriangle.subdivide ()).side f i = (oneTriangle.subdivide ()).side g j ∧ x.1 = f ∧
        x.2 = triangleEdge i t ∧ y.1 = g ∧ y.2 = triangleEdge j (σ t))
      (⟨.inr k, p⟩ : Σ _ : (oneTriangle.subdivide ()).Face, stdSimplex ℝ (Fin 3))
      ⟨.inr (k + 1), q⟩ := by
  rw [add_right_comm] at h
  obtain ⟨t, rfl, rfl⟩ := subAff_adj _ h
  exact .rel _ _ ⟨.inr k, .inr (k + 1), 1, 2, t,
    fun e => absurd (congrArg Prod.snd e) (by decide : (1 : Fin 3) ≠ 2),
    subdivide_oneTriangle_side_one k, rfl, rfl, rfl, rfl⟩

/-- The subdivision of `oneTriangle` at its face realised in `Δ²`, the new face `k` on the
triangle `v_{k+r} v_{k+r+1} c`: turned by `r` thirds of a turn. -/
def subReal (r : Fin 3) : (oneTriangle.subdivide ()).Realization (stdSimplex ℝ (Fin 3)) where
  toFun := ⟨subFun r, continuous_subFun r⟩
  isQuotientMap := IsClosedMap.isQuotientMap (continuous_subFun r).isClosedMap
    (continuous_subFun r) fun y => by
      obtain ⟨m, p, hp⟩ := exists_subAff_eq y
      exact ⟨⟨.inr (m - r), p⟩, Subtype.ext (by
        show subAff (m - r + r) p = y.1
        rw [sub_add_cancel, hp])⟩
  apply_eq_iff x y := by
    constructor
    · intro hxy
      obtain ⟨a | k, p⟩ := x
      · exact absurd rfl a.2
      obtain ⟨b | l, q⟩ := y
      · exact absurd rfl b.2
      have h : subAff (k + r) p = subAff (l + r) q := congrArg Subtype.val hxy
      rcases fin3_cases k l with rfl | rfl | rfl
      · obtain rfl := subAff_injective _ h
        exact .refl _
      · exact subFun_rel r k p q h
      · exact .symm _ _ (subFun_rel r l q p h.symm)
    · refine eqvGen_map _ ?_
      rintro ⟨x1, x2⟩ ⟨y1, y2⟩ ⟨f, g, i, j, t, hne, hs, h1, h2, h3, h4⟩
      simp only at h1 h2 h3 h4
      subst h1 h2 h3 h4
      rcases x1 with a | k <;> rcases y1 with b | l
      · exact absurd rfl a.2
      · exact absurd rfl a.2
      · exact absurd rfl b.2
      have hs' : ((if i = 0 then .inl k else .inr (k - i) : Fin 3 ⊕ Fin 3) =
          if j = 0 then .inl l else .inr (l - j)) := hs
      have hne' : ¬(k = l ∧ i = j) := fun e => hne (by rw [e.1, e.2])
      rcases fin3_glue_cases k l i j hne' hs' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · apply Subtype.ext
        show subAff (k + r) _ = subAff (k + 1 + r) _
        rw [add_right_comm]
        exact subAff_triangleEdge_one _ t
      · apply Subtype.ext
        show subAff (l + 1 + r) _ = subAff (l + r) _
        rw [add_right_comm, subAff_triangleEdge_one (l + r) (σ t), symm_symm]

/-- `oneTriangle` realised by the identity of `Δ²`. -/
def oneReal : oneTriangle.Realization (stdSimplex ℝ (Fin 3)) where
  toFun := ⟨fun x => x.2, continuous_sigma fun _ => continuous_id⟩
  isQuotientMap := IsClosedMap.isQuotientMap
    (Continuous.isClosedMap (continuous_sigma fun _ => continuous_id))
    (continuous_sigma fun _ => continuous_id) fun y => ⟨⟨(), y⟩, rfl⟩
  apply_eq_iff x y := by
    constructor
    · intro h
      obtain ⟨⟨⟩, p⟩ := x
      obtain ⟨⟨⟩, q⟩ := y
      obtain rfl : p = q := h
      exact .refl _
    · refine eqvGen_map _ ?_
      rintro ⟨x1, x2⟩ ⟨y1, y2⟩ ⟨f, g, i, j, t, hne, hs, h1, h2, h3, h4⟩
      exact absurd (by rw [show i = j from hs]) hne

/-- The first two clauses of `IsSubdivision` hold for `oneTriangle` in `Δ²` and each subdivision
`subReal r`, turned or not.
Catalogue: qt-con-stellar-subdivision-of-a-triangulated-surface. -/
theorem oneReal_subReal_first_two (r : Fin 3) :
    (∀ f x, (subReal r).toFun ⟨.inl f, x⟩ = oneReal.toFun ⟨f.1, x⟩) ∧
      ⋃ k, range (fun x => (subReal r).toFun ⟨.inr k, x⟩) =
        range fun x => oneReal.toFun ⟨(), x⟩ := by
  refine ⟨fun f => absurd rfl f.2, ?_⟩
  apply Set.ext
  intro y
  simp only [mem_iUnion, mem_range]
  refine ⟨fun _ => ⟨y, rfl⟩, fun _ => ?_⟩
  obtain ⟨m, p, hp⟩ := exists_subAff_eq y
  exact ⟨m - r, p, Subtype.ext (by rw [← hp]; exact congrArg (subAff · p) (sub_add_cancel m r))⟩

/-- Near miss: the subdivision of one triangle (three boundary edges) turned by a third of a turn
has the faces `≠ T` unchanged and its new faces filling `T`, yet is no subdivision: the side `0` of
the new face `0` starts at `v₁`, not at the start `v₀` of the side `0` of `T`.
Catalogue: qt-con-stellar-subdivision-of-a-triangulated-surface. -/
theorem isSubdivision_turned_near_miss :
    ((∀ f x, (subReal 1).toFun ⟨.inl f, x⟩ = oneReal.toFun ⟨f.1, x⟩) ∧
      ⋃ k, range (fun x => (subReal 1).toFun ⟨.inr k, x⟩) = range fun x => oneReal.toFun ⟨(), x⟩) ∧
      ¬oneReal.IsSubdivision (subReal 1) := by
  refine ⟨oneReal_subReal_first_two 1, fun h => ?_⟩
  have := congrArg (fun y : stdSimplex ℝ (Fin 3) => y.1 0) (h.2.2 0 0)
  simp only [triangleEdge_zero] at this
  change subAff (0 + 1) (vtx 0) 0 = (vtx 0).1 0 at this
  simp only [subAff, vtx, Fin.isValue, Pi.single_eq_same, zero_add, one_smul, ne_eq, one_ne_zero,
    not_false_eq_true, Pi.single_eq_of_ne, Fin.reduceAdd, zero_smul, add_zero, Fin.reduceEq,
    zero_div, Pi.add_apply, zero_ne_one, Pi.zero_apply] at this

/-- A separating example: there are a realised triangulation and a realised subdivision at a face
with the faces `≠ T` unchanged and the new faces filling `T` that are not a subdivision (the side
clause fails).
Catalogue: qt-con-stellar-subdivision-of-a-triangulated-surface. -/
theorem isSubdivision_rotated_not :
    ∃ (Δ : CombinatorialTriangulation) (T : Δ.Face) (R : Δ.Realization (stdSimplex ℝ (Fin 3)))
      (R' : (Δ.subdivide T).Realization (stdSimplex ℝ (Fin 3))),
      ((∀ f x, R'.toFun ⟨.inl f, x⟩ = R.toFun ⟨f.1, x⟩) ∧
        ⋃ k, range (fun x => R'.toFun ⟨.inr k, x⟩) = range fun x => R.toFun ⟨T, x⟩) ∧
        ¬R.IsSubdivision R' := by
  refine ⟨oneTriangle, (), oneReal, subReal 1, oneReal_subReal_first_two 1, fun h => ?_⟩
  have := congrArg (fun y : stdSimplex ℝ (Fin 3) => y.1 0) (h.2.2 0 0)
  simp only [triangleEdge_zero] at this
  change subAff (0 + 1) (vtx 0) 0 = (vtx 0).1 0 at this
  simp only [subAff, vtx, Fin.isValue, Pi.single_eq_same, zero_add, one_smul, ne_eq, one_ne_zero,
    not_false_eq_true, Pi.single_eq_of_ne, Fin.reduceAdd, zero_smul, add_zero, Fin.reduceEq,
    zero_div, Pi.add_apply, zero_ne_one, Pi.zero_apply] at this

/-- The subdivision of one triangle with the new face `k` on `v_k v_{k+1} c` is a subdivision: the
side `0` of the new face `k` is the side `k` of `T` pointwise.
Catalogue: qt-con-stellar-subdivision-of-a-triangulated-surface. -/
theorem isSubdivision_oneTriangle : oneReal.IsSubdivision (subReal 0) :=
  ⟨(oneReal_subReal_first_two 0).1, (oneReal_subReal_first_two 0).2, fun k t =>
    Subtype.ext (by
      show subAff (k + 0) _ = _
      rw [add_zero, subAff_triangleEdge_zero]
      rfl)⟩

/-- A realised triangulation with a realised stellar subdivision at one of its faces exists: one
triangle in `Δ²` with the three new faces around its barycentre.
Catalogue: qt-con-stellar-subdivision-of-a-triangulated-surface. -/
theorem exists_isSubdivision :
    ∃ (Δ : CombinatorialTriangulation) (T : Δ.Face) (R : Δ.Realization (stdSimplex ℝ (Fin 3)))
      (R' : (Δ.subdivide T).Realization (stdSimplex ℝ (Fin 3))), R.IsSubdivision R' :=
  ⟨oneTriangle, (), oneReal, subReal 0, isSubdivision_oneTriangle⟩

/-- On a triangulation `L` of a closed surface the side clause of `IsSubdivision` is redundant: the
first two clauses give it, through the face `≠ T` carrying the side `k` of `T` and `apply_eq_iff`
of `R'` and of `L.realization`.
Catalogue: qt-con-stellar-subdivision-of-a-triangulated-surface. -/
theorem isSubdivision_iff_of_closed {X : Type*} [TopologicalSpace X]
    (L : ClosedSurfaceTriangulation X) {T : L.comb.Face} (R' : (L.comb.subdivide T).Realization X) :
    L.realization.IsSubdivision R' ↔
      (∀ f x, R'.toFun ⟨.inl f, x⟩ = L.realization.toFun ⟨f.1, x⟩) ∧
        ⋃ k, range (fun x => R'.toFun ⟨.inr k, x⟩) = range fun x => L.realization.toFun ⟨T, x⟩ := by
  refine ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, fun k t => ?_⟩⟩
  obtain ⟨p, q, hpq, -⟩ := Nat.card_eq_two_iff.1 (L.isInteriorEdge (L.comb.side T k))
  obtain ⟨⟨⟨g, j⟩, hgj⟩, hne⟩ : ∃ p : {p : L.comb.Face × Fin 3 //
      L.comb.side p.1 p.2 = L.comb.side T k}, p.1 ≠ (T, k) := by
    by_contra hc
    push Not at hc
    exact hpq (Subtype.ext ((hc p).trans (hc q).symm))
  have hg : g ≠ T := by
    rintro rfl
    exact hne (Prod.ext rfl (L.side_injective g hgj))
  have e : R'.toFun ⟨.inr k, triangleEdge 0 t⟩ = R'.toFun ⟨.inl ⟨g, hg⟩, triangleEdge j (σ t)⟩ :=
    (R'.apply_eq_iff _ _).2 (.rel _ _ ⟨.inr k, .inl ⟨g, hg⟩, 0, j, t,
      fun h => Sum.inr_ne_inl (congrArg Prod.fst h), by
        show L.comb.subdivideSide T (.inr k) 0 = L.comb.subdivideSide T (.inl ⟨g, hg⟩) j
        simp only [subdivideSide, Sum.elim_inr, Sum.elim_inl, if_pos, hgj], rfl, rfl, rfl, rfl⟩)
  rw [e, h.1 ⟨g, hg⟩]
  exact (L.realization.apply_eq_iff _ _).2 (.rel _ _ ⟨g, T, j, k, σ t, hne, hgj, rfl, rfl, rfl,
    by rw [symm_symm]⟩)

section DualVertices

variable {X : Type*} [TopologicalSpace X]

/-- The barycentre of a face is glued to no other point: two points of the faces with the same
image, one of them a barycentre, are equal. -/
theorem eq_of_toFun_eq_of_bary {Δ : CombinatorialTriangulation} (R : Δ.IdealRealization X)
    {x y : Σ _ : Δ.Face, {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1}}
    (h : R.toFun x = R.toFun y) (hx : x.2.1.1 = fun _ => 1 / 3) : x = y := by
  refine eqvGen_eq (fun z : Σ _ : Δ.Face, {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1} =>
    z.2.1.1 = fun _ => 1 / 3) ?_ ((R.apply_eq_iff x y).1 h) (Or.inl hx)
  rintro x y ⟨f, g, i, j, t, -, -, -, hx, -, hy⟩
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := congrFun h (i + 2)
    rw [hx, triangleEdge_two] at this
    norm_num at this
  · have := congrFun h (j + 2)
    rw [hy, triangleEdge_two] at this
    norm_num at this

/-- The coordinates of the barycentre. -/
theorem ibary_val : ibary.1.1 = fun _ => 1 / 3 := by
  funext k
  fin_cases k <;> simp [ibary]

/-- One vertex of the dual graph for each face: the barycentres of different faces are different
points of the surface. -/
theorem bary_injective {Δ : CombinatorialTriangulation} (R : Δ.IdealRealization X) :
    Function.Injective fun f : Δ.Face => R.toFun ⟨f, ibary⟩ := fun _ _ h =>
  congrArg Sigma.fst (eq_of_toFun_eq_of_bary R h ibary_val)

/-- The vertices of the dual graph are the barycentres of the faces. -/
theorem dualVertices_eq_range {Δ : CombinatorialTriangulation} (R : Δ.IdealRealization X) :
    R.dualVertices = range fun f : Δ.Face => R.toFun ⟨f, ibary⟩ := by
  ext p
  constructor
  · rintro ⟨⟨f, x⟩, hx, rfl⟩
    refine ⟨f, congrArg (fun z => R.toFun ⟨f, z⟩) (Subtype.ext (Subtype.ext ?_))⟩
    rw [ibary_val]
    exact hx.symm
  · rintro ⟨f, rfl⟩
    exact ⟨_, ibary_val, rfl⟩

/-- The dual graph has exactly one vertex for each face. -/
theorem ncard_dualVertices {Δ : CombinatorialTriangulation} (R : Δ.IdealRealization X) :
    R.dualVertices.ncard = Nat.card Δ.Face := by
  rw [dualVertices_eq_range, ← Set.image_univ, Set.ncard_image_of_injective _ (bary_injective R),
    Set.ncard_univ]

/-- The dual graph of the four-punctured sphere `∂Δ³` has four vertices, that of the
once-punctured torus two. -/
theorem ncard_dualVertices_tetra_torus (R : tetra.IdealRealization X)
    (R' : puncturedTorus.IdealRealization X) :
    R.dualVertices.ncard = 4 ∧ R'.dualVertices.ncard = 2 := by
  rw [ncard_dualVertices, ncard_dualVertices]
  simp

/-- The dual graph of the once-punctured torus glued from its two ideal faces has two vertices. -/
theorem ncard_dualVertices_idealRealization_puncturedTorus :
    (idealRealization puncturedTorus).dualVertices.ncard = 2 := by
  rw [ncard_dualVertices]
  simp

/-- The midpoint of the side `i` of the ideal triangle. -/
def imid (i : Fin 3) : {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1} :=
  ⟨triangleEdge i ⟨1 / 2, by norm_num, by norm_num⟩, fun j => by
    rw [triangleEdge_apply]
    fin_cases i <;> fin_cases j <;> norm_num [Pi.single_apply] <;> split_ifs <;> norm_num⟩

/-- The coordinates of the midpoint of a side. -/
theorem imid_val (i : Fin 3) :
    (imid i).1.1 = (1 / 2 : ℝ) • (Pi.single i 1 + Pi.single (i + 1) 1) := by
  show ((triangleEdge i ⟨1 / 2, by norm_num, by norm_num⟩).1 : Fin 3 → ℝ) = _
  rw [triangleEdge_apply]
  funext k
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The dual graph crosses every edge of the triangulation: the midpoint of each side of each face
lies on the dual graph and on the edge that carries this side, and it is no vertex of the graph.
So each spoke runs from the barycentre of its face to the edge and ends there. -/
theorem mid_mem_dualGraph {Δ : CombinatorialTriangulation} (R : Δ.IdealRealization X)
    (f : Δ.Face) (i : Fin 3) :
    R.toFun ⟨f, imid i⟩ ∈ R.dualGraph ∩ R.edge (Δ.side f i) ∧
      R.toFun ⟨f, imid i⟩ ∉ R.dualVertices := by
  refine ⟨⟨⟨⟨f, imid i⟩, ⟨i, ?_⟩, rfl⟩, ⟨⟨f, imid i⟩, rfl, i, _, rfl, rfl⟩⟩, ?_⟩
  · rw [imid_val]
    exact right_mem_segment ℝ _ _
  · rintro ⟨y, hy, h⟩
    obtain rfl := eq_of_toFun_eq_of_bary R h hy
    have h2 : (imid i).1.1 (i + 2) = 1 / 3 := congrFun hy (i + 2)
    have h3 : (imid i).1.1 (i + 2) = 0 := triangleEdge_two i _
    rw [h3] at h2
    norm_num at h2

end DualVertices

section Subdivision

variable {X : Type*} [TopologicalSpace X] {Δ : CombinatorialTriangulation}

/-- A map that sends related points to equivalent points sends equivalent points to equivalent
points. -/
theorem eqvGen_lift {α β : Type*} {r : α → α → Prop} {r' : β → β → Prop} (φ : α → β)
    (h : ∀ x y, r x y → Relation.EqvGen r' (φ x) (φ y)) {x y : α} (hxy : Relation.EqvGen r x y) :
    Relation.EqvGen r' (φ x) (φ y) := by
  induction hxy with
  | rel x y hr => exact h x y hr
  | refl => exact .refl _
  | symm x y _ ih => exact .symm _ _ ih
  | trans x y z _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- The faces of the subdivision at `T` inside the faces of `Δ`: the faces `≠ T` by the identity,
the new face `k` affinely onto the triangle `v_k v_{k+1} c` of `T` (`c` the barycentre). -/
noncomputable def subMap (T : Δ.Face) (x : Σ _ : (Δ.subdivide T).Face, stdSimplex ℝ (Fin 3)) :
    Σ _ : Δ.Face, stdSimplex ℝ (Fin 3) :=
  Sum.elim (fun f : {f // f ≠ T} => ⟨f.1, x.2⟩)
    (fun k : Fin 3 => ⟨T, ⟨subAff k x.2, subAff_mem k x.2⟩⟩) x.1

/-- The map of the faces of the subdivision into the faces of `Δ` is continuous. -/
theorem continuous_subMap (T : Δ.Face) : Continuous (subMap T) := by
  refine continuous_sigma_iff.2 fun a => ?_
  rcases a with f | k
  · exact @continuous_sigmaMk Δ.Face (fun _ => stdSimplex ℝ (Fin 3)) _ f.1
  · exact (@continuous_sigmaMk Δ.Face (fun _ => stdSimplex ℝ (Fin 3)) _ T).comp
      ((continuous_subAff k).subtype_mk (subAff_mem k))

/-- The faces of the subdivision cover the faces of `Δ`. -/
theorem subMap_surjective (T : Δ.Face) : Function.Surjective (subMap T) := by
  rintro ⟨f, p⟩
  by_cases hf : f = T
  · subst hf
    obtain ⟨m, q, hq⟩ := exists_subAff_eq p
    exact ⟨⟨.inr m, q⟩, congrArg (Sigma.mk f) (Subtype.ext hq)⟩
  · exact ⟨⟨.inl ⟨f, hf⟩, p⟩, rfl⟩

/-- The side `0` of the new face `k` is the side `k` of `T`. -/
theorem subAff_triangleEdge_zero' (m : Fin 3) (t : I) :
    (⟨subAff m (triangleEdge 0 t), subAff_mem m _⟩ : stdSimplex ℝ (Fin 3)) = triangleEdge m t :=
  Subtype.ext (subAff_triangleEdge_zero m t)

/-- Two distinct inner sides of the new faces with one label are the sides `1` of the face `k`
and `2` of the face `k + 1`. -/
theorem fin3_inner_cases : ∀ k l i j : Fin 3, ¬(k = l ∧ i = j) → i ≠ 0 → j ≠ 0 → k - i = l - j →
    (i = 1 ∧ j = 2 ∧ l = k + 1) ∨ (i = 2 ∧ j = 1 ∧ k = l + 1) := by
  decide

/-- Glued points of the faces of the subdivision lie over glued points of the faces of `Δ`. -/
theorem subMap_rel (T : Δ.Face) (x y : Σ _ : (Δ.subdivide T).Face, stdSimplex ℝ (Fin 3))
    (h : closedRel (Δ.subdivide T) x y) :
    Relation.EqvGen (closedRel Δ) (subMap T x) (subMap T y) := by
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  obtain ⟨f, g, i, j, t, hne, hs, h1, h2, h3, h4⟩ := h
  simp only at h1 h2 h3 h4
  subst h1 h2 h3 h4
  rcases x1 with a | k <;> rcases y1 with b | l
  · have hs' : Δ.side a.1 i = Δ.side b.1 j := Sum.inl_injective hs
    exact .rel _ _ ⟨a.1, b.1, i, j, t, fun e => hne (by
      have e1 : a = b := Subtype.ext (congrArg Prod.fst e)
      have e2 : i = j := congrArg Prod.snd e
      rw [e1, e2]), hs', rfl, rfl, rfl, rfl⟩
  · have hs' : (Sum.inl (Δ.side a.1 i) : Δ.Edge ⊕ Fin 3) =
        if j = 0 then .inl (Δ.side T l) else .inr (l - j) := hs
    by_cases hj : j = 0
    · subst hj
      rw [if_pos rfl] at hs'
      refine .rel _ _ ⟨a.1, T, i, l, t, fun e => a.2 (congrArg Prod.fst e), Sum.inl_injective hs',
        rfl, rfl, rfl, ?_⟩
      exact subAff_triangleEdge_zero' l (σ t)
    · rw [if_neg hj] at hs'
      exact absurd hs' Sum.inl_ne_inr
  · have hs' : (if i = 0 then .inl (Δ.side T k) else .inr (k - i) : Δ.Edge ⊕ Fin 3) =
        Sum.inl (Δ.side b.1 j) := hs
    by_cases hi : i = 0
    · subst hi
      rw [if_pos rfl] at hs'
      refine .rel _ _ ⟨T, b.1, k, j, t, fun e => b.2 (congrArg Prod.fst e).symm,
        Sum.inl_injective hs', rfl, ?_, rfl, rfl⟩
      exact subAff_triangleEdge_zero' k t
    · rw [if_neg hi] at hs'
      exact absurd hs' Sum.inr_ne_inl
  · have hs' : (if i = 0 then .inl (Δ.side T k) else .inr (k - i) : Δ.Edge ⊕ Fin 3) =
        if j = 0 then .inl (Δ.side T l) else .inr (l - j) := hs
    have hne' : ¬(k = l ∧ i = j) := fun e => hne (by rw [e.1, e.2])
    by_cases hi : i = 0 <;> by_cases hj : j = 0
    · subst hi hj
      rw [if_pos rfl, if_pos rfl] at hs'
      refine .rel _ _ ⟨T, T, k, l, t, fun e => hne' ⟨(Prod.mk.inj e).2, rfl⟩,
        Sum.inl_injective hs', rfl, ?_, rfl, ?_⟩
      · exact subAff_triangleEdge_zero' k t
      · exact subAff_triangleEdge_zero' l (σ t)
    · rw [if_pos hi, if_neg hj] at hs'
      exact absurd hs' Sum.inl_ne_inr
    · rw [if_neg hi, if_pos hj] at hs'
      exact absurd hs' Sum.inr_ne_inl
    · rw [if_neg hi, if_neg hj] at hs'
      have e : subMap T ⟨.inr k, triangleEdge i t⟩ = subMap T ⟨.inr l, triangleEdge j (σ t)⟩ := by
        refine congrArg (Sigma.mk T) (Subtype.ext ?_)
        rcases fin3_inner_cases k l i j hne' hi hj (Sum.inr_injective hs') with
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · exact subAff_triangleEdge_one k t
        · show subAff (l + 1) _ = subAff l _
          rw [subAff_triangleEdge_one l (σ t), symm_symm]
      rw [e]
      exact .refl _

/-- Two points of new faces over one point of `T` are glued in the subdivision. -/
theorem mk_inr_eq (T : Δ.Face) {m m' : Fin 3} {q q' : stdSimplex ℝ (Fin 3)}
    (h : subAff m q = subAff m' q') :
    (Quot.mk (closedRel (Δ.subdivide T)) ⟨.inr m, q⟩ : Quot (closedRel (Δ.subdivide T))) =
      Quot.mk _ ⟨.inr m', q'⟩ := by
  have key : ∀ (k : Fin 3) (p p' : stdSimplex ℝ (Fin 3)), subAff k p = subAff (k + 1) p' →
      (Quot.mk (closedRel (Δ.subdivide T)) ⟨.inr k, p⟩ : Quot (closedRel (Δ.subdivide T))) =
        Quot.mk _ ⟨.inr (k + 1), p'⟩ := by
    intro k p p' hp
    obtain ⟨t, rfl, rfl⟩ := subAff_adj k hp
    exact Quot.sound ⟨.inr k, .inr (k + 1), 1, 2, t,
      fun e => absurd (congrArg Prod.snd e) (by decide : (1 : Fin 3) ≠ 2),
      ((subdivide_side_shared Δ T k).1).trans (subdivide_side_shared Δ T k).2.symm,
      rfl, rfl, rfl, rfl⟩
  rcases fin3_cases m m' with rfl | rfl | rfl
  · rw [subAff_injective _ h]
  · exact key m q q' h
  · exact (key m' q' q h.symm).symm

/-- The class in the subdivision of a point of a face of `Δ`. -/
noncomputable def subClass (T : Δ.Face) (a : Σ _ : Δ.Face, stdSimplex ℝ (Fin 3)) :
    Quot (closedRel (Δ.subdivide T)) :=
  open Classical in
  if h : a.1 = T then
    Quot.mk _ ⟨.inr (exists_subAff_eq a.2).choose, (exists_subAff_eq a.2).choose_spec.choose⟩
  else Quot.mk _ ⟨.inl ⟨a.1, h⟩, a.2⟩

/-- The class of a point of a face other than `T` is that of the same point of the same face. -/
theorem subClass_of_ne (T : Δ.Face) {f : Δ.Face} (hf : f ≠ T) (p : stdSimplex ℝ (Fin 3)) :
    subClass T ⟨f, p⟩ = Quot.mk _ ⟨.inl ⟨f, hf⟩, p⟩ :=
  dif_neg hf

/-- The class of a point of `T` is that of any point of a new face over it. -/
theorem subClass_self (T : Δ.Face) (p : stdSimplex ℝ (Fin 3)) (m : Fin 3)
    (q : stdSimplex ℝ (Fin 3)) (h : subAff m q = p.1) :
    subClass T ⟨T, p⟩ = Quot.mk _ ⟨.inr m, q⟩ := by
  rw [subClass, dif_pos rfl]
  exact mk_inr_eq T ((exists_subAff_eq p).choose_spec.choose_spec.trans h.symm)

/-- The class of the image of a point of the subdivision is the class of that point. -/
theorem subClass_subMap (T : Δ.Face) (x : Σ _ : (Δ.subdivide T).Face, stdSimplex ℝ (Fin 3)) :
    subClass T (subMap T x) = Quot.mk _ x := by
  obtain ⟨a | k, p⟩ := x
  · exact subClass_of_ne T a.2 p
  · exact subClass_self T _ k p rfl

/-- Glued points of the faces of `Δ` have one class in the subdivision. -/
theorem subClass_rel (T : Δ.Face) (a b : Σ _ : Δ.Face, stdSimplex ℝ (Fin 3))
    (h : closedRel Δ a b) : subClass T a = subClass T b := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  obtain ⟨f, g, i, j, t, hne, hs, h1, h2, h3, h4⟩ := h
  simp only at h1 h2 h3 h4
  subst h1 h2 h3 h4
  by_cases hf : a1 = T <;> by_cases hg : b1 = T
  · obtain rfl : T = a1 := hf.symm
    obtain rfl : T = b1 := hg.symm
    rw [subClass_self T _ i (triangleEdge 0 t) (subAff_triangleEdge_zero i t),
      subClass_self T _ j (triangleEdge 0 (σ t)) (subAff_triangleEdge_zero j (σ t))]
    exact Quot.sound ⟨.inr i, .inr j, 0, 0, t, fun e => hne (by
      rw [Sum.inr_injective (congrArg Prod.fst e)]), congrArg Sum.inl hs, rfl, rfl, rfl, rfl⟩
  · obtain rfl : T = a1 := hf.symm
    rw [subClass_self T _ i (triangleEdge 0 t) (subAff_triangleEdge_zero i t),
      subClass_of_ne T hg]
    exact Quot.sound ⟨.inr i, .inl ⟨b1, hg⟩, 0, j, t,
      fun e => Sum.inr_ne_inl (congrArg Prod.fst e), congrArg Sum.inl hs, rfl, rfl, rfl, rfl⟩
  · obtain rfl : T = b1 := hg.symm
    rw [subClass_of_ne T hf,
      subClass_self T _ j (triangleEdge 0 (σ t)) (subAff_triangleEdge_zero j (σ t))]
    exact Quot.sound ⟨.inl ⟨a1, hf⟩, .inr j, i, 0, t,
      fun e => Sum.inl_ne_inr (congrArg Prod.fst e), congrArg Sum.inl hs, rfl, rfl, rfl, rfl⟩
  · rw [subClass_of_ne T hf, subClass_of_ne T hg]
    exact Quot.sound ⟨.inl ⟨a1, hf⟩, .inl ⟨b1, hg⟩, i, j, t, fun e => hne (by
      have e1 : a1 = b1 := congrArg Subtype.val (Sum.inl_injective (congrArg Prod.fst e))
      have e2 : i = j := congrArg Prod.snd e
      rw [e1, e2]), congrArg Sum.inl hs, rfl, rfl, rfl, rfl⟩

/-- The stellar subdivision of a realised triangulation at the face `T`: the new face `k` is the
triangle `v_k v_{k+1} c` of `T`, `c` the barycentre of `T`. -/
noncomputable def subdivideRealization (R : Δ.Realization X) (T : Δ.Face) :
    (Δ.subdivide T).Realization X where
  toFun := R.toFun.comp ⟨subMap T, continuous_subMap T⟩
  isQuotientMap := R.isQuotientMap.comp (IsClosedMap.isQuotientMap
    (continuous_subMap T).isClosedMap (continuous_subMap T) (subMap_surjective T))
  apply_eq_iff x y := by
    show R.toFun (subMap T x) = R.toFun (subMap T y) ↔ _
    rw [R.apply_eq_iff]
    constructor
    · intro h
      have e : subClass T (subMap T x) = subClass T (subMap T y) :=
        eqvGen_map (subClass T) (subClass_rel T) h
      rw [subClass_subMap, subClass_subMap] at e
      exact Quot.eqvGen_exact e
    · exact eqvGen_lift (subMap T) (subMap_rel T)

/-- Every realised triangulation has a stellar subdivision at each of its faces. -/
theorem isSubdivision_subdivideRealization (R : Δ.Realization X) (T : Δ.Face) :
    R.IsSubdivision (subdivideRealization R T) := by
  refine ⟨fun f x => rfl, ?_, fun k t => ?_⟩
  · apply Set.ext
    intro y
    simp only [mem_iUnion, mem_range]
    constructor
    · rintro ⟨k, p, rfl⟩
      exact ⟨⟨subAff k p, subAff_mem k p⟩, rfl⟩
    · rintro ⟨p, rfl⟩
      obtain ⟨m, q, hq⟩ := exists_subAff_eq p
      exact ⟨m, q, congrArg (fun z => R.toFun ⟨T, z⟩) (Subtype.ext hq)⟩
  · exact congrArg (fun z => R.toFun ⟨T, z⟩) (subAff_triangleEdge_zero' k t)

/-- A triangulation of a closed surface with a stellar subdivision: the sphere `∂Δ³`, subdivided
at its face `0` into six faces. -/
theorem exists_isSubdivision_tetra :
    ∃ R' : (tetra.subdivide (0 : Fin 4)).Realization (Quot (closedRel tetra)),
      tetraTriangulation.realization.IsSubdivision R' :=
  ⟨_, isSubdivision_subdivideRealization _ _⟩

/-- A stellar subdivision adds three edges and two faces. -/
theorem card_subdivide (Δ : CombinatorialTriangulation) (T : Δ.Face) :
    Nat.card (Δ.subdivide T).Edge = Nat.card Δ.Edge + 3 ∧
      Nat.card (Δ.subdivide T).Face = Nat.card Δ.Face + 2 := by
  classical
  refine ⟨?_, ?_⟩
  · show Nat.card (Δ.Edge ⊕ Fin 3) = _
    rw [Nat.card_sum, Nat.card_fin]
  · show Nat.card ({f // f ≠ T} ⊕ Fin 3) = _
    have h1 : Nat.card {f // f ≠ T} = Nat.card Δ.Face - 1 := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
        Fintype.card_subtype_eq]
    have h2 : 0 < Nat.card Δ.Face := Nat.card_pos_iff.2 ⟨⟨T⟩, inferInstance⟩
    rw [Nat.card_sum, Nat.card_fin, h1]
    omega

/-- A stellar subdivision of a triangulation with `n` edges has `n + 3` edges, and two more faces.
Catalogue: qt-con-stellar-subdivision-of-a-triangulated-surface. -/
theorem isSubdivision_card {T : Δ.Face} {R : Δ.Realization X}
    {R' : (Δ.subdivide T).Realization X} (_ : R.IsSubdivision R') :
    Nat.card (Δ.subdivide T).Edge = Nat.card Δ.Edge + 3 ∧
      Nat.card (Δ.subdivide T).Face = Nat.card Δ.Face + 2 :=
  card_subdivide Δ T

/-- In a stellar subdivision the new edge `e'_{n+k+2}` is the side `1` of the new face `k` and the
side `2` of the new face `k + 1`, run through in opposite senses: the two faces are glued along it.
It starts at the corner of `T` in which the side `k` of `T` ends.
Catalogue: qt-con-stellar-subdivision-of-a-triangulated-surface. -/
theorem isSubdivision_new_edge {T : Δ.Face} {R : Δ.Realization X}
    {R' : (Δ.subdivide T).Realization X} (h : R.IsSubdivision R') (k : Fin 3) (t : I) :
    R'.toFun ⟨.inr k, triangleEdge 1 t⟩ = R'.toFun ⟨.inr (k + 1), triangleEdge 2 (σ t)⟩ ∧
      R'.toFun ⟨.inr k, triangleEdge 1 0⟩ = R.toFun ⟨T, triangleEdge k 1⟩ := by
  refine ⟨(R'.apply_eq_iff _ _).2 (.rel _ _ ⟨.inr k, .inr (k + 1), 1, 2, t,
    fun e => (by decide : (1 : Fin 3) ≠ 2) (congrArg Prod.snd e), ?_, rfl, rfl, rfl, rfl⟩), ?_⟩
  · rw [(subdivide_side_shared Δ T k).1, (subdivide_side_shared Δ T k).2]
  · rw [← h.2.2 k 1, triangleEdge_one, triangleEdge_zero]
    rfl

/-- In a stellar subdivision of a triangulated surface the new edge `e'_{n+j}` lies opposite the
side `e_j` of `T`: no face of the subdivision has both among its sides.
Catalogue: qt-con-stellar-subdivision-of-a-triangulated-surface. -/
theorem isSubdivision_opposite (L : ClosedSurfaceTriangulation X) {T : L.comb.Face}
    {R' : (L.comb.subdivide T).Realization X} (_ : L.realization.IsSubdivision R') (j : Fin 3)
    (F : (L.comb.subdivide T).Face) (i i' : Fin 3)
    (hi : (L.comb.subdivide T).side F i = .inr j) :
    (L.comb.subdivide T).side F i' ≠ .inl (L.comb.side T j) := by
  rcases F with f | k
  · exact absurd hi (by simp [subdivide, subdivideSide])
  have hi0 : i ≠ 0 := by
    rintro rfl
    exact absurd hi (by simp [subdivide, subdivideSide])
  rw [subdivide_side_inr _ _ _ _ hi0] at hi
  have hj : k - i = j := Sum.inr_injective hi
  by_cases hi' : i' = 0
  · subst hi'
    intro e
    have e' : L.comb.side T k = L.comb.side T j := by
      have e2 : (L.comb.subdivide T).side (.inr k) 0 = .inl (L.comb.side T k) := by
        simp [subdivide, subdivideSide]
      rw [e2] at e
      exact Sum.inl_injective e
    have hkj : k = j := L.side_injective T e'
    rw [hkj] at hj
    exact hi0 (sub_eq_self.1 hj)
  · rw [subdivide_side_inr _ _ _ _ hi']
    exact Sum.inr_ne_inl

/-- The sides of the subdivision that are the new edge `e'_{n+j}`: the side `1` of the new face
`j + 1` and the side `2` of the new face `j + 2`, and no other. -/
theorem subdivide_side_eq_inr_iff (Δ : CombinatorialTriangulation) (T : Δ.Face) (j : Fin 3)
    (F : (Δ.subdivide T).Face) (i : Fin 3) :
    (Δ.subdivide T).side F i = .inr j ↔ F = .inr (j + 1) ∧ i = 1 ∨ F = .inr (j + 2) ∧ i = 2 := by
  rcases F with f | k
  · simp [subdivide, subdivideSide]
  · by_cases hi : i = 0
    · subst hi
      simp [subdivide, subdivideSide]
    · rw [subdivide_side_inr _ _ _ _ hi]
      have key : ∀ k j i : Fin 3, i ≠ 0 →
          (k - i = j ↔ k = j + 1 ∧ i = 1 ∨ k = j + 2 ∧ i = 2) := by
        decide
      constructor
      · intro h
        rcases (key k j i hi).1 (Sum.inr_injective h) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨congrArg Sum.inr h1, h2⟩
        · exact Or.inr ⟨congrArg Sum.inr h1, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact congrArg Sum.inr ((key k j i hi).2 (Or.inl ⟨Sum.inr_injective h1, h2⟩))
        · exact congrArg Sum.inr ((key k j i hi).2 (Or.inr ⟨Sum.inr_injective h1, h2⟩))

/-- In a stellar subdivision the new edge `e'_{n+j}` is the side `1` of the new face `j + 1` and
the side `2` of the new face `j + 2`, and no other side of a face: it is not a side of the new
face `j`, the one which keeps the side `e_j` of `T`.
Catalogue: qt-con-stellar-subdivision-of-a-triangulated-surface. -/
theorem isSubdivision_side_eq_inr_iff {T : Δ.Face} {R : Δ.Realization X}
    {R' : (Δ.subdivide T).Realization X} (_ : R.IsSubdivision R') (j : Fin 3)
    (F : (Δ.subdivide T).Face) (i : Fin 3) :
    (Δ.subdivide T).side F i = .inr j ↔ F = .inr (j + 1) ∧ i = 1 ∨ F = .inr (j + 2) ∧ i = 2 :=
  subdivide_side_eq_inr_iff Δ T j F i

/-- A realised stellar subdivision with the labelling of its new edges: one triangle in `Δ²`,
subdivided at its barycentre; the new edge `e'_{n+j}` is the side `1` of the new face `j + 1` and
the side `2` of the new face `j + 2`, and no other side of a face.
Catalogue: qt-con-stellar-subdivision-of-a-triangulated-surface. -/
theorem exists_isSubdivision_side_eq_inr_iff :
    ∃ (Δ : CombinatorialTriangulation) (T : Δ.Face) (R : Δ.Realization (stdSimplex ℝ (Fin 3)))
      (R' : (Δ.subdivide T).Realization (stdSimplex ℝ (Fin 3))), R.IsSubdivision R' ∧
        ∀ (j : Fin 3) (F : (Δ.subdivide T).Face) (i : Fin 3),
          (Δ.subdivide T).side F i = .inr j ↔
            F = .inr (j + 1) ∧ i = 1 ∨ F = .inr (j + 2) ∧ i = 2 :=
  ⟨oneTriangle, (), oneReal, subReal 0, isSubdivision_oneTriangle,
    subdivide_side_eq_inr_iff _ _⟩

end Subdivision

end BonahonTriangulationSanity
