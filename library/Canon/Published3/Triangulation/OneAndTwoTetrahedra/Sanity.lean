import Canon.Lemmas.Links3.Triangulation.LensTetrahedron
import Canon.Published3.Triangulation.OneAndTwoTetrahedra
import Canon.TuraevViro.IdealTriangulation

/-!
# Tests of the triangulations by one and by two tetrahedra

* The spaces: the double of a tetrahedron without ideal vertices is the three-sphere
  (`doubled_sphere`), and the tetrahedron with its sides glued by a rotation is the lens space
  `L(4, 1)` (`rotated_lensSpace`), which is not the three-sphere (`rotated_ne_sphere`).
* The cells: the double has two tetrahedra, four faces, six edges and one vertex for each vertex
  that is not ideal (`card_doubled`), and it is an ideal triangulation when all are ideal
  (`doubled_isIdeal_iff`); the rotated tetrahedron has two faces, two edges and one vertex
  (`card_rotated`), and its edges have the degrees two and four (`degree_rotated`).
-/

namespace Published3

namespace OneAndTwoTetrahedraSanity

open TuraevViro

/-- The double of a tetrahedron without ideal vertices triangulates the three-sphere. -/
theorem doubled_sphere :
    Nonempty (DoubledSpace (fun _ => False) ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  ⟨DoubledSphere.homeomorph⟩

/-- The tetrahedron with its sides glued by a rotation triangulates the lens space `L(4, 1)`. -/
theorem rotated_lensSpace : Nonempty (RotatedSpace ≃ₜ Manifold3.LensSpace 4 1) :=
  ⟨LensTetrahedron.homeomorph⟩

/-- The edges of the double are the edges of the tetrahedron. -/
def doubledEdgeEquiv (I : Fin 4 → Prop) : (doubledTetrahedron I).Edge ≃ TetEdge where
  toFun := Quot.lift (fun x => x.2) fun _ _ ⟨_, _, _, _, h⟩ =>
    Subtype.ext (h.trans Finset.image_id).symm
  invFun s := (doubledTetrahedron I).edge false s
  left_inv e := by
    induction e using Quot.ind with
    | _ x =>
      obtain ⟨b, s⟩ := x
      obtain ⟨f, hf⟩ : ∃ f, f ∉ s.1 := by revert s; decide
      cases b
      · rfl
      · exact Quot.sound ⟨f, rfl, hf, rfl, Finset.image_id.symm⟩
  right_inv _ := rfl

/-- The vertices of the double are the vertices of the tetrahedron that are not ideal. -/
def doubledVertexEquiv (I : Fin 4 → Prop) : (doubledTetrahedron I).Vertex ≃ {a // ¬ I a} where
  toFun := Quot.lift (fun x => ⟨x.1.2, x.2⟩) fun _ _ ⟨_, _, _, h⟩ =>
    Subtype.ext (congrArg Prod.snd h).symm
  invFun a := Quot.mk _ ⟨(false, a.1), a.2⟩
  left_inv v := by
    induction v using Quot.ind with
    | _ x =>
      obtain ⟨⟨b, a⟩, ha⟩ := x
      obtain ⟨f, hf⟩ := exists_ne a
      cases b
      · rfl
      · exact Quot.sound ⟨f, rfl, hf.symm, rfl⟩
  right_inv _ := rfl

/-- The double of a tetrahedron has two tetrahedra, four faces, six edges, and one vertex for each
vertex of the tetrahedron that is not ideal. -/
theorem card_doubled (I : Fin 4 → Prop) :
    Nat.card (doubledTetrahedron I).Tet = 2 ∧ Nat.card (doubledTetrahedron I).Face = 4 ∧
      Nat.card (doubledTetrahedron I).Edge = 6 ∧
      Nat.card (doubledTetrahedron I).Vertex = Nat.card {a // ¬ I a} := by
  refine ⟨Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ?_,
    Nat.card_congr (doubledVertexEquiv I)⟩
  rw [Nat.card_congr (doubledEdgeEquiv I), Nat.card_eq_fintype_card]
  decide

/-- The double of a tetrahedron is an ideal triangulation exactly when all vertices are ideal. -/
theorem doubled_isIdeal_iff (I : Fin 4 → Prop) :
    (doubledTetrahedron I).IsIdeal ↔ ∀ a, I a := by
  refine ⟨fun h => h.1 false, fun h => ⟨fun _ => h, ?_⟩⟩
  rintro ⟨t, b, c, hbc, h⟩
  have key : ∀ x y, Relation.EqvGen (doubledTetrahedron I).DirectedEdgeStep x y → x.2 = y.2 := by
    intro x y h
    induction h with
    | rel x y h =>
      obtain ⟨f, -, -, -, h⟩ := h
      exact (congrArg Prod.snd h).symm
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  exact hbc (congrArg Prod.fst (key _ _ h))

/-- Whether an edge of the tetrahedron is one of the two diagonals `{0, 2}` and `{1, 3}`, which the
rotation exchanges. -/
def isDiagonal (s : TetEdge) : Bool :=
  s.1 = {0, 2} ∨ s.1 = {1, 3}

/-- The rotation of an edge that lies in the side opposite to `0` or in that opposite to `2` is
glued to this edge. -/
theorem rotated_edge_eq {s s' : TetEdge} (h : 0 ∉ s.1 ∨ 2 ∉ s.1)
    (h' : s'.1 = s.1.image (finRotate 4)) :
    rotatedTetrahedron.edge () s = rotatedTetrahedron.edge () s' := by
  rcases h with h | h
  · exact Quot.sound ⟨(0 : Fin 2), rfl, h, rfl, h'⟩
  · exact Quot.sound ⟨(1 : Fin 2), rfl, h, rfl, h'⟩

/-- Two edges of the tetrahedron are glued in the rotated tetrahedron exactly when both or neither
are diagonals. -/
theorem rotated_edge_eq_iff (s s' : TetEdge) :
    rotatedTetrahedron.edge () s = rotatedTetrahedron.edge () s' ↔
      isDiagonal s = isDiagonal s' := by
  constructor
  · have key : ∀ (f : Fin 2) (s s' : TetEdge), (rotatedSide (f, false)).2 ∉ s.1 →
        s'.1 = s.1.image (finRotate 4) → isDiagonal s = isDiagonal s' := by decide
    exact fun h => congrArg (Quot.lift (fun x : Unit × TetEdge => isDiagonal x.2)
      fun _ _ ⟨f, _, h, _, e⟩ => key f _ _ h e) h
  · have h₁ : rotatedTetrahedron.edge () ⟨{1, 2}, rfl⟩ = rotatedTetrahedron.edge () ⟨{2, 3}, rfl⟩ :=
      rotated_edge_eq (by decide) (by decide)
    have h₂ : rotatedTetrahedron.edge () ⟨{2, 3}, rfl⟩ = rotatedTetrahedron.edge () ⟨{0, 3}, rfl⟩ :=
      rotated_edge_eq (by decide) (by decide)
    have h₃ : rotatedTetrahedron.edge () ⟨{0, 3}, rfl⟩ = rotatedTetrahedron.edge () ⟨{0, 1}, rfl⟩ :=
      rotated_edge_eq (by decide) (by decide)
    have h₄ : rotatedTetrahedron.edge () ⟨{1, 3}, rfl⟩ = rotatedTetrahedron.edge () ⟨{0, 2}, rfl⟩ :=
      rotated_edge_eq (by decide) (by decide)
    have key : ∀ s, rotatedTetrahedron.edge () s =
        rotatedTetrahedron.edge () (if isDiagonal s then ⟨{0, 2}, rfl⟩ else ⟨{0, 1}, rfl⟩) := by
      intro s
      have hs : s = ⟨{0, 1}, rfl⟩ ∨ s = ⟨{0, 2}, rfl⟩ ∨ s = ⟨{0, 3}, rfl⟩ ∨ s = ⟨{1, 2}, rfl⟩ ∨
          s = ⟨{1, 3}, rfl⟩ ∨ s = ⟨{2, 3}, rfl⟩ := by revert s; decide
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [rfl, rfl, h₃, h₁.trans (h₂.trans h₃), h₄, h₂.trans h₃]
    intro h
    rw [key s, key s', h]

/-- The edges of the rotated tetrahedron: one from the diagonals and one from the other edges. -/
noncomputable def rotatedEdgeEquiv : rotatedTetrahedron.Edge ≃ Bool :=
  Equiv.ofBijective (Quot.lift (fun x => isDiagonal x.2)
    fun x y h => (rotated_edge_eq_iff x.2 y.2).1 (Quot.sound h))
    ⟨fun e e' => Quot.induction_on₂ e e' fun x y h => (rotated_edge_eq_iff x.2 y.2).2 h,
      fun b => ⟨rotatedTetrahedron.edge () (if b then ⟨{0, 2}, rfl⟩ else ⟨{0, 1}, rfl⟩),
        by cases b <;> rfl⟩⟩

/-- All four vertices of the tetrahedron are glued in the rotated tetrahedron. -/
theorem rotated_vertex_eq (v w : rotatedTetrahedron.Vertex) : v = w := by
  let mk : Fin 4 → rotatedTetrahedron.Vertex := fun a => Quot.mk _ ⟨((), a), id⟩
  have step : ∀ a, mk a = mk (finRotate 4 a) := by
    intro a
    by_cases h : a = 0
    · exact Quot.sound ⟨(1 : Fin 2), rfl, by subst h; decide, rfl⟩
    · exact Quot.sound ⟨(0 : Fin 2), rfl, h, rfl⟩
  have h₁ : mk 0 = mk 1 := step 0
  have h₂ : mk 1 = mk 2 := step 1
  have h₃ : mk 2 = mk 3 := step 2
  have key : ∀ v, v = mk 0 := by
    intro v
    induction v using Quot.ind with
    | _ x =>
      obtain ⟨⟨⟨⟩, a⟩, _⟩ := x
      change mk a = mk 0
      fin_cases a
      exacts [rfl, h₁.symm, (h₁.trans h₂).symm, (h₁.trans (h₂.trans h₃)).symm]
  rw [key v, key w]

/-- The rotated tetrahedron has one tetrahedron, two faces, two edges and one vertex. -/
theorem card_rotated :
    Nat.card rotatedTetrahedron.Tet = 1 ∧ Nat.card rotatedTetrahedron.Face = 2 ∧
      Nat.card rotatedTetrahedron.Edge = 2 ∧ Nat.card rotatedTetrahedron.Vertex = 1 := by
  refine ⟨Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ?_, ?_⟩
  · rw [Nat.card_congr rotatedEdgeEquiv, Nat.card_eq_fintype_card, Fintype.card_bool]
  · exact Nat.card_eq_one_iff_exists.2 ⟨Quot.mk _ ⟨((), 0), id⟩, fun v => rotated_vertex_eq v _⟩

/-- Two edges of the tetrahedron make up one edge of the rotated tetrahedron, and four the other. -/
theorem degree_rotated :
    Nat.card {s // rotatedTetrahedron.edge () s = rotatedTetrahedron.edge () ⟨{0, 2}, rfl⟩} = 2 ∧
      Nat.card {s // rotatedTetrahedron.edge () s = rotatedTetrahedron.edge () ⟨{0, 1}, rfl⟩} =
        4 := by
  simp only [rotated_edge_eq_iff, Nat.card_eq_fintype_card]
  decide

/-- The tetrahedron with its sides glued by a rotation is not the three-sphere. -/
theorem rotated_ne_sphere :
    IsEmpty (RotatedSpace ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  have h := Manifold3.ComplexSphere.isEmpty_homeomorph_sphere_of_cyclic (m := 1)
    (f := Manifold3.LensSpace.mk 4 1) isQuotientMap_quotient_mk'
    (Circle.isPrimitiveRoot_exp_two_pi_div 4 (by norm_num)) (by norm_num) isCoprime_one_right
    fun _ _ => Quotient.eq (r := Manifold3.lensSetoid 4 1)
  exact ⟨fun e => h.false (LensTetrahedron.homeomorph.symm.trans e)⟩

end OneAndTwoTetrahedraSanity

end Published3
