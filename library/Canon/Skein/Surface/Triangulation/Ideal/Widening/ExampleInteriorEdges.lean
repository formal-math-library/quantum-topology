import Canon.Skein.Surface.Triangulation.Ideal

noncomputable section

open Set unitInterval CombinatorialTriangulation

namespace IdealInteriorEdgesExample

/-- The self-folded triangle: one face whose sides `0, 1, 2` carry the edges `a, a, b`
(`a = 0`, `b = 1`). -/
abbrev selfFolded : CombinatorialTriangulation where
  Edge := Fin 2
  Face := Unit
  side _ i := if i = 2 then 1 else 0
  card_side e := by rw [Nat.card_eq_fintype_card]; revert e; decide

/-- The edge `a` of the self-folded triangle is interior: two sides carry it. -/
theorem isInteriorEdge_zero : selfFolded.IsInteriorEdge 0 := by
  unfold IsInteriorEdge; rw [Nat.card_eq_fintype_card]; decide

/-- The edge `b` of the self-folded triangle is not interior: one side carries it. -/
theorem not_isInteriorEdge_one : ¬ selfFolded.IsInteriorEdge 1 := by
  unfold IsInteriorEdge; rw [Nat.card_eq_fintype_card]; decide

/-- For every ideal realization `T` of the self-folded triangle, the union `E̊` of the interior
edges is the edge `a`.
Catalogue: qt-def-interior-edge-of-an-ideal-triangulation. -/
theorem interiorEdges_selfFolded {X : Type*} [TopologicalSpace X]
    (T : selfFolded.IdealRealization X) : T.interiorEdges = T.edge 0 := by
  ext z
  simp only [IdealRealization.interiorEdges, mem_iUnion]
  constructor
  · rintro ⟨e, he, hz⟩
    change Fin 2 at e
    fin_cases e
    · exact hz
    · exact (not_isInteriorEdge_one he).elim
  · exact fun hz => ⟨0, isInteriorEdge_zero, hz⟩

/-- On the side `i` of the ideal triangle, the coordinate `i + 2` vanishes. -/
theorem triangleEdge_apply_add_two (i : Fin 3) (t : I) : (triangleEdge i t).1 (i + 2) = 0 := by
  fin_cases i <;> simp [triangleEdge]

/-- Two distinct sides of the self-folded face carry one edge only when that edge is `a`. -/
theorem side_eq_zero_of_ne {f g : Unit} {i j : Fin 3} (hne : i ≠ j)
    (h : selfFolded.side f i = selfFolded.side g j) : selfFolded.side f i = 0 := by
  cases f; cases g; revert i j; decide

/-- The sides of the self-folded face that carry `a` are the sides `0` and `1`. -/
theorem eq_zero_or_eq_one_of_side {f : Unit} {i : Fin 3} (h : selfFolded.side f i = 0) :
    i = 0 ∨ i = 1 := by
  cases f; revert i; decide

/-- A point of the cut surface that lies on no side carrying `a` is glued to nothing but itself:
in every ideal realization of the self-folded triangle its image has no other preimage. -/
theorem apply_eq_iff_of_not_side {X : Type*} [TopologicalSpace X]
    (T : selfFolded.IdealRealization X) (q : selfFolded.CutSurface)
    (hq : ∀ i t, selfFolded.side () i = 0 → q.2.1 ≠ triangleEdge i t)
    (x : selfFolded.CutSurface) : T.toFun x = T.toFun q ↔ x = q := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have key : ∀ a b, Relation.EqvGen (fun x y : selfFolded.CutSurface => ∃ f g i j t,
      (f, i) ≠ (g, j) ∧ selfFolded.side f i = selfFolded.side g j ∧ x.1 = f ∧
        x.2.1 = triangleEdge i t ∧ y.1 = g ∧ y.2.1 = triangleEdge j (σ t)) a b →
      (a = q ↔ b = q) := by
    intro a b hab
    induction hab with
    | rel a b hab =>
      obtain ⟨f, g, i, j, t, hne, hs, -, ha, -, hb⟩ := hab
      have hij : i ≠ j := fun h => hne (Prod.ext (Subsingleton.elim _ _) h)
      have hi := side_eq_zero_of_ne hij hs
      have hj := side_eq_zero_of_ne hij.symm hs.symm
      refine iff_of_false (fun h => ?_) (fun h => ?_)
      · subst h; exact hq i t hi ha
      · subst h; exact hq j (σ t) hj hb
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact (key x q ((T.apply_eq_iff x q).1 h)).2 rfl

/-- A point of the cut surface on no side carrying `a` is mapped off the edge `a`. -/
theorem apply_notMem_edge_zero {X : Type*} [TopologicalSpace X]
    (T : selfFolded.IdealRealization X) (q : selfFolded.CutSurface)
    (hq : ∀ i t, selfFolded.side () i = 0 → q.2.1 ≠ triangleEdge i t) :
    T.toFun q ∉ T.edge 0 := by
  rintro ⟨x, hx, i, t, hi, hxt⟩
  rw [apply_eq_iff_of_not_side T q hq x] at hx
  subst hx
  exact hq i t hi hxt

/-- The gluing relation of the self-folded triangle: the point `t` of one side carrying `a` to
the point `1 - t` of the other. -/
def foldedGlue (x y : selfFolded.CutSurface) : Prop :=
  ∃ f g i j t, (f, i) ≠ (g, j) ∧ selfFolded.side f i = selfFolded.side g j ∧ x.1 = f ∧
    x.2.1 = triangleEdge i t ∧ y.1 = g ∧ y.2.1 = triangleEdge j (σ t)

/-- The once-punctured monogon: the face of the self-folded triangle, its vertices removed, with
its two sides `a` glued, in the quotient topology. -/
abbrev Monogon : Type := Quot foldedGlue

/-- The self-folded ideal triangulation of the once-punctured monogon (the gluing map). -/
def monogonRealization : selfFolded.IdealRealization Monogon where
  toFun := ⟨Quot.mk _, continuous_quot_mk⟩
  isQuotientMap := isQuotientMap_quot_mk
  apply_eq_iff _ _ := ⟨Quot.eqvGen_exact, Quot.eqvGen_sound⟩

/-- The parameter `1/2` of a side. -/
def half : I := ⟨1 / 2, by norm_num, by norm_num⟩

/-- The midpoint `(1/2, 1/2, 0)` of the side `0` of the face, which carries `a`. -/
def midA : selfFolded.CutSurface :=
  ⟨(), ⟨triangleEdge 0 half, by
    intro j; fin_cases j <;> norm_num [triangleEdge, half, Pi.single_apply]⟩⟩

/-- The midpoint `(1/2, 0, 1/2)` of the side `2` of the face, which carries `b`. -/
def midB : selfFolded.CutSurface :=
  ⟨(), ⟨triangleEdge 2 half, by
    have h : (2 : Fin 3) + 1 = 0 := rfl
    intro j; fin_cases j <;> norm_num [triangleEdge, half, Pi.single_apply, h, Fin.ext_iff]⟩⟩

/-- The centroid `(1/3, 1/3, 1/3)` of the face. -/
def centroid : selfFolded.CutSurface :=
  ⟨(), ⟨⟨fun _ => 1 / 3, fun _ => by norm_num, by rw [Fin.sum_univ_three]; norm_num⟩,
    fun _ => by norm_num⟩⟩

/-- The centroid lies on no side of the face. -/
theorem centroid_not_side (i : Fin 3) (t : I) (_ : selfFolded.side () i = 0) :
    centroid.2.1 ≠ triangleEdge i t := by
  intro h
  have h2 := congrArg (fun x : stdSimplex ℝ (Fin 3) => x.1 (i + 2)) h
  simp only at h2
  rw [triangleEdge_apply_add_two] at h2
  norm_num [centroid] at h2

/-- The midpoint of the side `2` lies on neither side carrying `a`. -/
theorem midB_not_side (i : Fin 3) (t : I) (hi : selfFolded.side () i = 0) :
    midB.2.1 ≠ triangleEdge i t := by
  intro h
  have h2 := congrArg (fun x : stdSimplex ℝ (Fin 3) => x.1 (i + 2)) h
  simp only at h2
  rw [triangleEdge_apply_add_two] at h2
  have h12 : (1 : Fin 3) + 2 = 0 := rfl
  have h21 : (2 : Fin 3) + 1 = 0 := rfl
  rcases eq_zero_or_eq_one_of_side hi with rfl | rfl <;>
    norm_num [midB, triangleEdge, half, Pi.single_apply, h12, h21, Fin.ext_iff] at h2

/-- In the once-punctured monogon, `E̊` is the edge `a`; it holds the midpoint of `a`, and misses
the centroid of the face and the midpoint of the boundary edge `b`, which lies on `b`.
Catalogue: qt-def-interior-edge-of-an-ideal-triangulation. -/
theorem monogon_interiorEdges :
    monogonRealization.interiorEdges = monogonRealization.edge 0 ∧
      monogonRealization.toFun midA ∈ monogonRealization.interiorEdges ∧
      monogonRealization.toFun centroid ∉ monogonRealization.interiorEdges ∧
      monogonRealization.toFun midB ∉ monogonRealization.interiorEdges ∧
      monogonRealization.toFun midB ∈ monogonRealization.edge 1 := by
  rw [interiorEdges_selfFolded]
  exact ⟨rfl, ⟨midA, rfl, 0, half, by decide, rfl⟩,
    apply_notMem_edge_zero _ _ centroid_not_side, apply_notMem_edge_zero _ _ midB_not_side,
    ⟨midB, rfl, 2, half, by decide, rfl⟩⟩

/-- Non-degeneracy: in the once-punctured monogon `E̊` is neither empty, nor the whole surface, nor
the union of all edges (the boundary edge `b` is left out).
Catalogue: qt-def-interior-edge-of-an-ideal-triangulation. -/
theorem monogon_interiorEdges_nondegenerate :
    monogonRealization.interiorEdges ≠ ∅ ∧ monogonRealization.interiorEdges ≠ univ ∧
      monogonRealization.interiorEdges ≠
        monogonRealization.edge 0 ∪ monogonRealization.edge 1 := by
  obtain ⟨-, hA, hC, hB, hB1⟩ := monogon_interiorEdges
  refine ⟨fun h => ?_, fun h => hC (by rw [h]; exact mem_univ _),
    fun h => hB (by rw [h]; exact Or.inr hB1)⟩
  rw [h] at hA
  exact hA

end IdealInteriorEdgesExample
