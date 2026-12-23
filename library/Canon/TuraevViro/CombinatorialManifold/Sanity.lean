import Canon.Lemmas.CombinatorialMap.MoveMaps
import Canon.Lemmas.TuraevViro.Choices
import Canon.Lemmas.TuraevViro.DoubleBall
import Canon.Lemmas.TuraevViro.SmallManifolds
import Canon.TuraevViro.CombinatorialManifold

/-!
# Tests for combinatorial 3-manifolds

* Two balls glued along their boundary loops form a closed manifold with one vertex, one edge and
  one pair of glued 2-cells from each side: twice the vertex number is two, and nothing lies on
  the boundary.
* The ball cut by one loop has two free 2-cells, its edge and vertex are on the boundary, and
  twice its vertex number is one.
* A ball whose two loops of the figure eight are glued to each other pinches: the link of the
  vertex is an annulus, so it is not a manifold.
* A triangulated ball, the tetrahedron, has four vertices on the boundary and four free
  triangles; two tetrahedra glued along their boundaries are a closed manifold with four
  interior vertices.
* A cell bounded by four bigons between two vertices, glued in two pairs, closes up with a
  vertex whose link is a torus, so it is not a manifold either.
* A 2-cell glued to itself is not allowed.
* Glued cells can fail to be a manifold: the pinched ball is a gluing of cells.
* One free 3-cell is a manifold when its boundary is a loop on the sphere, and not when it is
  the torus with one vertex.
* Orientations of the edges and first sides exist on every manifold, and glued 2-cells have as
  many sides.
-/

namespace TuraevViro.CombinatorialManifoldSanity

open CombinatorialMapB

/-- Orientations of the edges exist. -/
theorem edgeOrientation_exists (M : CombinatorialThreeManifold) : Nonempty M.EdgeOrientation :=
  M.nonempty_edgeOrientation

/-- First sides exist. -/
theorem firstSides_exists (M : CombinatorialThreeManifold) : Nonempty M.FirstSides :=
  M.nonempty_firstSides

/-- An oriented edge and the opposite one are never identified, so an orientation takes opposite
values on the two sides of an interior 2-cell along an edge. -/
theorem orientation_glue (M : CombinatorialThreeManifold) (o : M.EdgeOrientation)
    (d : Σ p, M.Dart p) (hd : M.toCellGluing.IsInterior d) : o.1 (M.glue d) = !o.1 d :=
  o.2.2 d hd

/-- All sides of the 2-cell of the other side are glued to sides of the first. -/
theorem glue_step (M : CombinatorialThreeManifold) (d : Σ p, M.Dart p)
    (hd : M.toCellGluing.IsInterior d) :
    M.glue (M.toCellGluing.step.symm d) = M.toCellGluing.step (M.glue d) :=
  M.glue_step_symm hd

/-- No edge is glued to itself reversed, so the glued space is a manifold along its edges. -/
theorem edge_not_reversed (M : CombinatorialThreeManifold) (d : Σ p, M.Dart p) :
    ¬ Relation.EqvGen M.toCellGluing.SameDirection d (M.toCellGluing.flip d) :=
  M.not_eqvGen_flip d

/-- In the sphere from two balls nothing is free. -/
theorem twoBalls_isInterior : ∀ d, twoBalls.toCellGluing.IsInterior d :=
  TuraevViro.twoBalls_isInterior

/-- The sphere from two balls has no boundary. -/
theorem twoBalls_boundaryFace : IsEmpty twoBalls.BoundaryFace :=
  ⟨fun t => by
    obtain ⟨x, hx⟩ := (twoBalls.sphere t.1.1).face_surjective t.1.2
    exact t.2 ⟨t.1.1, x⟩ (congrArg (Sigma.mk t.1.1) hx) (twoBalls_isInterior _)⟩

/-- The sphere from two balls has no edge on the boundary. -/
theorem twoBalls_boundaryEdge : IsEmpty twoBalls.BoundaryEdge :=
  ⟨fun e => by obtain ⟨d, hd, -⟩ := e.2; exact hd (twoBalls_isInterior d)⟩

/-- The sphere from two balls has one edge. -/
theorem twoBalls_edge : ∀ e e' : twoBalls.toCellGluing.MEdge, e = e' :=
  TuraevViro.twoBalls_edge

/-- The sphere from two balls has one vertex, an interior one. -/
theorem twoBalls_twiceVertexNumber : twoBalls.twiceVertexNumber = 2 :=
  TuraevViro.twoBalls_twiceVertexNumber

/-- The ball has one vertex, on the boundary. -/
theorem loopBall_twiceVertexNumber : loopBall.twiceVertexNumber = 1 := by
  have hb : ∀ v : loopBall.toCellGluing.MVertex, loopBall.toCellGluing.IsBoundaryVertex v := by
    intro v
    induction v using Quot.ind with
    | mk w =>
      exact ⟨⟨(), (0 : Fin 2)⟩, fun h => h rfl,
        congrArg (Quot.mk _) (Sigma.ext rfl (heq_of_eq (@Subsingleton.elim (Fin 1) _ _ _)))⟩
  have e1 : {v : loopBall.toCellGluing.MVertex | ¬ loopBall.toCellGluing.IsBoundaryVertex v} = ∅ :=
    Set.eq_empty_of_forall_notMem fun v h => h (hb v)
  have e2 : {v : loopBall.toCellGluing.MVertex | loopBall.toCellGluing.IsBoundaryVertex v} =
      {Quot.mk _ ⟨(), (0 : Fin 1)⟩} := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨hb _, fun v _ => ?_⟩
    induction v using Quot.ind with
    | mk w => exact congrArg (Quot.mk _) (Sigma.ext rfl (heq_of_eq (@Subsingleton.elim (Fin 1) _ _ _)))
  rw [CombinatorialThreeManifold.twiceVertexNumber, e1, e2]
  simp
  exact ⟨_, rfl⟩

/-- The ball has two free 2-cells. -/
theorem loopBall_boundaryFace : Nat.card loopBall.BoundaryFace = 2 := by
  rw [show Nat.card loopBall.BoundaryFace = Nat.card (Σ _ : Unit, Fin 2) from
    Nat.card_congr (Equiv.subtypeUnivEquiv fun _ _ _ h => h rfl)]
  simp

/-- The tetrahedron is a triangulated ball: its four vertices and its four triangles are on the
boundary. -/
theorem tetrahedron_ball :
    (freeBall tetrahedron hasGenus_tetrahedron).twiceVertexNumber = 4 ∧
      Nat.card (freeBall tetrahedron hasGenus_tetrahedron).BoundaryFace = 4 := by
  refine ⟨(freeBall_twiceVertexNumber _ _).trans (by simp), ?_⟩
  rw [show Nat.card (freeBall tetrahedron hasGenus_tetrahedron).BoundaryFace =
      Nat.card (Σ _ : Unit, Fin 4) from
    Nat.card_congr (Equiv.subtypeUnivEquiv fun _ _ _ h => h rfl)]
  simp

/-- Two tetrahedra glued along their boundaries are a closed manifold, the 3-sphere with four
vertices, which lie in the interior. -/
theorem tetrahedron_double :
    (doubleBall tetrahedron hasGenus_tetrahedron).twiceVertexNumber = 8 ∧
      IsEmpty (doubleBall tetrahedron hasGenus_tetrahedron).BoundaryFace := by
  refine ⟨(doubleBall_twiceVertexNumber _ _).trans (by simp), ⟨fun t => ?_⟩⟩
  obtain ⟨x, hx⟩ := ((doubleBall tetrahedron hasGenus_tetrahedron).sphere t.1.1).face_surjective
    t.1.2
  exact t.2 ⟨t.1.1, x⟩ (congrArg (Sigma.mk t.1.1) hx)
    (doubleBallCells_isInterior tetrahedron hasGenus_tetrahedron _)

/-- The figure eight with its two loops glued to each other: the cells of a pinched ball. -/
@[reducible]
def pinchedCells : CellGluing where
  Cell := Unit
  Dart _ := Fin 4
  Vertex _ := Fin 1
  Edge _ := Fin 2
  Face _ := Fin 3
  sphere _ := figureEightSphere
  glue :=
    { toFun := fun x => ⟨x.1, ![2, 1, 0, 3] x.2⟩
      invFun := fun x => ⟨x.1, ![2, 1, 0, 3] x.2⟩
      left_inv := by decide
      right_inv := by decide }
  hasGenus_sphere _ := hasGenus_figureEightSphere
  glue_glue := by decide
  glue_next_eq_iff := by decide
  next_glue_next := by decide
  face_glue_ne := by decide

/-- The pinched ball is not a manifold. -/
theorem not_manifold_pinched :
    ¬ ∃ M : CombinatorialThreeManifold, M.toCellGluing = pinchedCells := by
  rintro ⟨⟨G, h⟩, hG⟩
  subst hG
  let v : pinchedCells.MVertex := Quot.mk _ ⟨(), (0 : Fin 1)⟩
  have hi : ∀ d : Σ _ : Unit, Fin 4, pinchedCells.IsInterior d ↔ d.2 = 0 ∨ d.2 = 2 := by
    unfold CellGluing.IsInterior
    decide
  have hb : pinchedCells.IsBoundaryVertex v := ⟨⟨(), (1 : Fin 4)⟩,
    fun hh => absurd ((hi _).1 hh) (by decide),
    congrArg (Quot.mk _) (Sigma.ext rfl (heq_of_eq (@Subsingleton.elim (Fin 1) _ _ _)))⟩
  have h2 := (h v).1 hb
  have hall : ∀ d, pinchedCells.vertexOf d = v := fun d =>
    congrArg (Quot.mk _) (Sigma.ext rfl (heq_of_eq (@Subsingleton.elim (Fin 1) _ _ _)))
  have e1 : {d | pinchedCells.vertexOf d = v} = Set.univ := Set.eq_univ_of_forall hall
  have e2 : {d | pinchedCells.vertexOf d = v ∧ pinchedCells.IsInterior d} =
      {(⟨(), 0⟩ : Σ _ : Unit, Fin 4), ⟨(), 2⟩} :=
    Set.ext fun d => ⟨fun hd => by
      obtain ⟨⟨⟩, x⟩ := d
      rcases (hi _).1 hd.2 with rfl | rfl <;> simp,
      fun hd => ⟨hall d, (hi d).2 (by obtain rfl | rfl := hd <;> simp)⟩⟩
  have e3 : {d | pinchedCells.vertexOf d = v ∧ ¬ pinchedCells.IsInterior d} =
      {(⟨(), 1⟩ : Σ _ : Unit, Fin 4), ⟨(), 3⟩} :=
    Set.ext fun d => ⟨fun hd => by
      obtain ⟨⟨⟩, x⟩ := d
      have := mt (hi ⟨(), x⟩).2 hd.2
      fin_cases x <;> simp_all,
      fun hd => ⟨hall d, fun hh => by obtain rfl | rfl := hd <;> exact absurd ((hi _).1 hh) (by decide)⟩⟩
  have e4 : {w | Quot.mk pinchedCells.SameVertex w = v} = Set.univ :=
    Set.eq_univ_of_forall fun w =>
      congrArg (Quot.mk _) (Sigma.ext rfl (heq_of_eq (@Subsingleton.elim (Fin 1) _ _ _)))
  have hle : (Quot.mk pinchedCells.SameDirection '' Set.univ).ncard ≤ 2 := by
    refine (Set.ncard_le_ncard (t := {Quot.mk _ ⟨(), (0 : Fin 4)⟩, Quot.mk _ ⟨(), (1 : Fin 4)⟩})
      ?_ (Set.toFinite _)).trans (Set.ncard_insert_le _ _ |>.trans (by simp))
    rintro _ ⟨⟨⟨⟩, x⟩, -, rfl⟩
    have h0 : Quot.mk pinchedCells.SameDirection ⟨(), (0 : Fin 4)⟩ =
        Quot.mk pinchedCells.SameDirection ⟨(), (3 : Fin 4)⟩ :=
      Quot.sound ⟨(hi _).2 (Or.inl rfl), rfl⟩
    have h2 : Quot.mk pinchedCells.SameDirection ⟨(), (2 : Fin 4)⟩ =
        Quot.mk pinchedCells.SameDirection ⟨(), (1 : Fin 4)⟩ :=
      Quot.sound ⟨(hi _).2 (Or.inr rfl), rfl⟩
    fin_cases x
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr h2
    · exact Or.inl h0.symm
  rw [CellGluing.twiceLinkEulerChar, e1, e2, e3, e4, Set.ncard_pair (by decide),
    Set.ncard_pair (by decide), Set.ncard_univ] at h2
  simp at h2 hle
  omega

/-- One cell bounded by four bigons between two vertices, with the first bigon glued to the second
and the third to the fourth: nothing is free and the link of the vertex is a torus, so this
closed pseudo-manifold is not a manifold. -/
theorem not_manifold_torusLink (hN : quadSphere.HasGenus 0) :
    ¬ ∃ M : CombinatorialThreeManifold, M.toCellGluing =
      { Cell := Unit, Dart := fun _ => Fin 8, Vertex := fun _ => Fin 2, Edge := fun _ => Fin 4,
        Face := fun _ => Fin 4, sphere := fun _ => quadSphere, hasGenus_sphere := fun _ => hN,
        glue :=
          { toFun := fun x => ⟨x.1, ![1, 0, 3, 2, 7, 6, 5, 4] x.2⟩
            invFun := fun x => ⟨x.1, ![1, 0, 3, 2, 7, 6, 5, 4] x.2⟩
            left_inv := by decide
            right_inv := by decide },
        glue_glue := by decide, glue_next_eq_iff := by decide, next_glue_next := by decide,
        face_glue_ne := by decide } := by
  rintro ⟨⟨G, h⟩, hG⟩
  subst hG
  let G : CellGluing :=
    { Cell := Unit, Dart := fun _ => Fin 8, Vertex := fun _ => Fin 2, Edge := fun _ => Fin 4,
      Face := fun _ => Fin 4, sphere := fun _ => quadSphere, hasGenus_sphere := fun _ => hN,
      glue :=
        { toFun := fun x => ⟨x.1, ![1, 0, 3, 2, 7, 6, 5, 4] x.2⟩
          invFun := fun x => ⟨x.1, ![1, 0, 3, 2, 7, 6, 5, 4] x.2⟩
          left_inv := by decide
          right_inv := by decide },
      glue_glue := by decide, glue_next_eq_iff := by decide, next_glue_next := by decide,
      face_glue_ne := by decide }
  have hint : ∀ d : Σ _ : Unit, Fin 8, G.IsInterior d :=
    show ∀ d : Σ _ : Unit, Fin 8, (⟨d.1, ![1, 0, 3, 2, 7, 6, 5, 4] d.2⟩ : Σ _ : Unit, Fin 8) ≠ d by
      decide
  have hsd : ∀ a : Fin 8, Quot.mk G.SameDirection ⟨(), a⟩ = Quot.mk G.SameDirection
      (⟨(), ![5, 4, 7, 6, 3, 2, 1, 0] a⟩ : Σ _ : Unit, Fin 8) := fun a =>
    Quot.sound ⟨hint _, show (⟨(), ![5, 4, 7, 6, 3, 2, 1, 0] a⟩ : Σ _ : Unit, Fin 8) =
      ⟨(), quadSphere.flip (![1, 0, 3, 2, 7, 6, 5, 4] a)⟩ by revert a; decide⟩
  let v : G.MVertex := Quot.mk _ ⟨(), (0 : Fin 2)⟩
  have hw : ∀ w, Quot.mk G.SameVertex w = v := by
    have h1 : Quot.mk G.SameVertex ⟨(), (0 : Fin 2)⟩ = Quot.mk G.SameVertex ⟨(), (1 : Fin 2)⟩ :=
      Quot.sound ⟨⟨(), (0 : Fin 8)⟩, hint _, rfl, rfl⟩
    rintro ⟨⟨⟩, x⟩
    fin_cases x
    exacts [rfl, h1.symm]
  have hall : ∀ d, G.vertexOf d = v := fun d => hw _
  have h4 := (h v).2 fun ⟨d, hd, _⟩ => hd (hint d)
  change G.twiceLinkEulerChar v = 4 at h4
  have e1 : {d | G.vertexOf d = v} = Set.univ := Set.eq_univ_of_forall hall
  have e2 : {d | G.vertexOf d = v ∧ G.IsInterior d} = Set.univ :=
    Set.eq_univ_of_forall fun d => ⟨hall d, hint d⟩
  have e3 : {d | G.vertexOf d = v ∧ ¬ G.IsInterior d} = ∅ :=
    Set.eq_empty_of_forall_notMem fun d hd => hd.2 (hint d)
  have e4 : {w | Quot.mk G.SameVertex w = v} = Set.univ := Set.eq_univ_of_forall hw
  have hle : (Quot.mk G.SameDirection '' Set.univ).ncard ≤ 2 := by
    refine (Set.ncard_le_ncard
      (t := {Quot.mk _ ⟨(), (0 : Fin 8)⟩, Quot.mk _ ⟨(), (1 : Fin 8)⟩}) ?_ (Set.toFinite _)).trans
      (Set.ncard_insert_le _ _ |>.trans (by simp))
    rintro _ ⟨⟨⟨⟩, x⟩, -, rfl⟩
    fin_cases x
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inl ((hsd 0).trans (hsd 5)).symm
    · exact Or.inr ((hsd 1).trans (hsd 4)).symm
    · exact Or.inr (hsd 1).symm
    · exact Or.inl (hsd 0).symm
    · exact Or.inr ((hsd 1).trans ((hsd 4).trans (hsd 3))).symm
    · exact Or.inl ((hsd 0).trans ((hsd 5).trans (hsd 2))).symm
  rw [CellGluing.twiceLinkEulerChar, e1, e2, e3, e4, Set.ncard_univ, Set.ncard_univ] at h4
  simp [G] at h4 hle
  omega

/-- Not every gluing of cells is a manifold. -/
theorem not_every_gluing_manifold :
    ¬ ∀ G : CellGluing, ∃ M : CombinatorialThreeManifold, M.toCellGluing = G := fun h =>
  not_manifold_pinched (h pinchedCells)

/-- A 2-cell may not be glued to itself: one cell bounded by a segment, with one 2-cell, has
nothing glued. -/
theorem not_selfGlued (G : CellGluing) [Subsingleton G.Cell] [∀ p, Subsingleton (G.Face p)]
    (d : Σ p, G.Dart p) : G.glue d = d := by
  by_contra h
  refine G.face_glue_ne d h (Sigma.ext (Subsingleton.elim _ _) ?_)
  exact Subsingleton.helim (congrArg G.Face (Subsingleton.elim _ _)) _ _

/-- The boundary of a 3-cell is a sphere: it is never the torus with one vertex, two edges and
one face. -/
theorem not_torus_boundary (G : CellGluing) (p : G.Cell) :
    ¬ (Nat.card (G.Vertex p) = 1 ∧ Nat.card (G.Edge p) = 2 ∧ Nat.card (G.Face p) = 1) := by
  rintro ⟨hv, he, hf⟩
  have h := (G.hasGenus_sphere p).2.2
  rw [hv, he, hf] at h
  omega

/-- Two paired faces have the same number of sides. -/
theorem paired_faces_sides (M : CombinatorialThreeManifold) (b : M.FirstSides) {i : Σ p, M.Face p}
    (h : M.partner b i ≠ i) : (M.sides b (M.partner b i)).length = (M.sides b i).length := by
  rw [M.sides_partner b h, List.length_map, List.length_reverse]

/-- One cell bounded by a loop on the sphere, with both 2-cells free, is a manifold. -/
theorem manifold_ball (hN : loopSphere.HasGenus 0) : ∃ M : CombinatorialThreeManifold,
    M.toCellGluing =
      { Cell := Unit, Dart := fun _ => Fin 2, Vertex := fun _ => Fin 1, Edge := fun _ => Fin 1,
        Face := fun _ => Fin 2, sphere := fun _ => loopSphere, hasGenus_sphere := fun _ => hN,
        glue := 1, glue_glue := fun _ => rfl, glue_next_eq_iff := fun _ => iff_of_true rfl rfl,
        next_glue_next := fun _ h => absurd rfl h, face_glue_ne := fun _ h => absurd rfl h } :=
  ⟨loopBall, rfl⟩

end TuraevViro.CombinatorialManifoldSanity
