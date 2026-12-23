import Canon.Topology.Surface.MarkedSurface.Triangulation

noncomputable section

open Set unitInterval CombinatorialTriangulation

namespace IdealTriangleExample

/-- The square cut along a diagonal: two faces, with sides `(0, 1, 4)` and `(2, 3, 4)`
counterclockwise; the edges `0, 1, 2, 3` are the four boundary segments and `4` is the diagonal,
the one arc.
See more: fomin-shapiro-thurston-triangulated-surfaces, Definition 2.6, prose.

Catalogue: qt-def-ideal-triangle-of-an-ideal-triangulation. -/
abbrev square : CombinatorialTriangulation where
  Edge := Fin 5
  Face := Fin 2
  side T i := ![![0, 1, 4], ![2, 3, 4]] T i
  card_side e := by rw [Nat.card_eq_fintype_card]; revert e; decide

/-- The points of the two faces: each face is `Δ²` minus its three vertices.
See more: fomin-shapiro-thurston-triangulated-surfaces, Definition 2.6, prose.

Catalogue: qt-def-ideal-triangle-of-an-ideal-triangulation. -/
abbrev FacePoint : Type :=
  Σ _ : square.Face, {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1}

/-- The gluing of the square: the point at `t` on a side is glued to the point at `1 - t` on the
other side carrying the same edge; only the diagonal is carried by two sides.
See more: fomin-shapiro-thurston-triangulated-surfaces, Definition 2.6, prose.

Catalogue: qt-def-ideal-triangle-of-an-ideal-triangulation. -/
def gluing (x y : FacePoint) : Prop :=
  ∃ f g i j t, (f, i) ≠ (g, j) ∧ square.side f i = square.side g j ∧ x.1 = f ∧
    x.2.1 = triangleEdge i t ∧ y.1 = g ∧ y.2.1 = triangleEdge j (σ t)

/-- The glued square: the two faces modulo the gluing along the diagonal, with the quotient
topology; a square with its four corners removed.
See more: fomin-shapiro-thurston-triangulated-surfaces, Definition 2.6, prose.

Catalogue: qt-def-ideal-triangle-of-an-ideal-triangulation. -/
abbrev GluedSquare : Type := Quot gluing

/-- The ideal triangulation of the glued square by its diagonal: the quotient map from the two
faces.
See more: fomin-shapiro-thurston-triangulated-surfaces, Definition 2.6, prose.
Catalogue: qt-def-ideal-triangle-of-an-ideal-triangulation. -/
def realization : square.IdealRealization GluedSquare where
  toFun := ⟨Quot.mk _, continuous_quot_mk⟩
  isQuotientMap := isQuotientMap_quot_mk
  apply_eq_iff _ _ := ⟨Quot.eqvGen_exact, Quot.eqvGen_sound⟩

/-- A point of a face lies on the diagonal side, the third side `e₃` of the face.
See more: fomin-shapiro-thurston-triangulated-surfaces, Definition 2.6, prose.

Catalogue: qt-def-ideal-triangle-of-an-ideal-triangulation. -/
def OnDiagonal (x : FacePoint) : Prop := ∃ t, x.2.1 = triangleEdge 2 t

/-- Two different sides of the square carrying one edge are the two diagonal sides.
See more: fomin-shapiro-thurston-triangulated-surfaces, Definition 2.6, prose.

Catalogue: qt-def-ideal-triangle-of-an-ideal-triangulation. -/
theorem side_eq_side : ∀ (f g : Fin 2) (i j : Fin 3), (f, i) ≠ (g, j) →
    square.side f i = square.side g j → i = 2 ∧ j = 2 := by
  decide

/-- Points that the gluing identifies, if different, both lie on the diagonal.
See more: fomin-shapiro-thurston-triangulated-surfaces, Definition 2.6, prose.

Catalogue: qt-def-ideal-triangle-of-an-ideal-triangulation. -/
theorem eq_or_onDiagonal {x y : FacePoint} (h : Relation.EqvGen gluing x y) :
    x = y ∨ (OnDiagonal x ∧ OnDiagonal y) := by
  induction h with
  | rel x y h =>
    obtain ⟨f, g, i, j, t, hne, hs, rfl, hx, rfl, hy⟩ := h
    obtain ⟨rfl, rfl⟩ := side_eq_side _ _ _ _ hne hs
    exact Or.inr ⟨⟨t, hx⟩, ⟨σ t, hy⟩⟩
  | refl => exact Or.inl rfl
  | symm x y _ ih =>
    rcases ih with rfl | ⟨hx, hy⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hy, hx⟩
  | trans x y z _ _ ih ih' =>
    rcases ih with rfl | ⟨hx, hy⟩
    · exact ih'
    · rcases ih' with rfl | ⟨-, hz⟩
      · exact Or.inr ⟨hx, hy⟩
      · exact Or.inr ⟨hx, hz⟩

/-- The centre of `Δ²`, all three barycentric coordinates `1/3`; not a vertex.
See more: fomin-shapiro-thurston-triangulated-surfaces, Definition 2.6, prose.

Catalogue: qt-def-ideal-triangle-of-an-ideal-triangulation. -/
def centre : {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1} :=
  ⟨⟨fun _ => 1 / 3, fun _ => by norm_num, by simp⟩,
    fun _ => by norm_num⟩

/-- The centre of a face is not on its diagonal side: its coordinate at `v₁` is `1/3`, not `0`.
See more: fomin-shapiro-thurston-triangulated-surfaces, Definition 2.6, prose.

Catalogue: qt-def-ideal-triangle-of-an-ideal-triangulation. -/
theorem not_onDiagonal_centre (f : Fin 2) : ¬OnDiagonal ⟨f, centre⟩ := by
  rintro ⟨t, ht⟩
  have h := congrFun (congrArg Subtype.val ht) 1
  change (1 / 3 : ℝ) =
    (1 - (t : ℝ)) * (Pi.single (2 : Fin 3) 1 : Fin 3 → ℝ) 1 +
      t * (Pi.single (2 + 1 : Fin 3) 1 : Fin 3 → ℝ) 1 at h
  rw [Pi.single_apply, Pi.single_apply, if_neg (by decide), if_neg (by decide)] at h
  norm_num at h

/-- The centre of the face `f` lies in the ideal triangle of `g` exactly when `f = g`: the open
faces are not glued to anything.
See more: fomin-shapiro-thurston-triangulated-surfaces, Definition 2.6, prose.
Catalogue: qt-def-ideal-triangle-of-an-ideal-triangulation. -/
theorem centre_mem_idealTriangle_iff (f g : Fin 2) :
    realization.toFun ⟨f, centre⟩ ∈ realization.idealTriangle g ↔ f = g := by
  constructor
  · rintro ⟨p, hp⟩
    rcases eq_or_onDiagonal ((realization.apply_eq_iff _ _).1 hp) with h | ⟨-, h⟩
    · exact (congrArg Sigma.fst h).symm
    · exact (not_onDiagonal_centre f h).elim
  · rintro rfl
    exact ⟨centre, rfl⟩

/-- Each ideal triangle of the square is nonempty.
See more: fomin-shapiro-thurston-triangulated-surfaces, Definition 2.6, prose.
Catalogue: qt-def-ideal-triangle-of-an-ideal-triangulation. -/
theorem idealTriangle_nonempty (f : Fin 2) : (realization.idealTriangle f).Nonempty :=
  ⟨_, (centre_mem_idealTriangle_iff f f).2 rfl⟩

/-- The two ideal triangles of the square are different sets.
See more: fomin-shapiro-thurston-triangulated-surfaces, Definition 2.6, prose.
Catalogue: qt-def-ideal-triangle-of-an-ideal-triangulation. -/
theorem idealTriangle_zero_ne_one : realization.idealTriangle 0 ≠ realization.idealTriangle 1 := by
  intro h
  have h0 := (centre_mem_idealTriangle_iff 0 0).2 rfl
  rw [h, centre_mem_idealTriangle_iff] at h0
  exact absurd h0 (by decide)

/-- No ideal triangle of the square is the whole glued square: the centre of the other face lies
outside it.
See more: fomin-shapiro-thurston-triangulated-surfaces, Definition 2.6, prose.
Catalogue: qt-def-ideal-triangle-of-an-ideal-triangulation. -/
theorem idealTriangle_ne_univ (f : Fin 2) : realization.idealTriangle f ≠ univ := by
  intro h
  have h1 : realization.toFun ⟨f + 1, centre⟩ ∈ realization.idealTriangle f := by
    rw [h]; exact mem_univ _
  rw [centre_mem_idealTriangle_iff] at h1
  exact (show ∀ g : Fin 2, g + 1 ≠ g by decide) f h1

/-- A point `e₃(t)` of the open diagonal side of `Δ²` is not a vertex: `0 < t < 1`.
See more: fomin-shapiro-thurston-triangulated-surfaces, Definition 2.6, prose.

Catalogue: qt-def-ideal-triangle-of-an-ideal-triangulation. -/
theorem triangleEdge_two_ne_one (t : I) (ht0 : (t : ℝ) ≠ 0) (ht1 : (t : ℝ) ≠ 1) (j : Fin 3) :
    (triangleEdge 2 t).1 j ≠ 1 := by
  change (1 - (t : ℝ)) * (Pi.single (2 : Fin 3) 1 : Fin 3 → ℝ) j +
    t * (Pi.single (2 + 1 : Fin 3) 1 : Fin 3 → ℝ) j ≠ 1
  fin_cases j <;> simp <;> intro h
  · exact ht1 (by simpa using congrArg Subtype.val h)
  · exact ht0 (by simpa using congrArg Subtype.val h)

/-- The diagonal of the square lies in each of its two ideal triangles.
See more: fomin-shapiro-thurston-triangulated-surfaces, Definition 2.6, prose.
Catalogue: qt-def-ideal-triangle-of-an-ideal-triangulation. -/
theorem edge_diagonal_subset_idealTriangle (f : Fin 2) :
    realization.edge 4 ⊆ realization.idealTriangle f := by
  rintro z ⟨x, rfl, k, t, hk, hx⟩
  have hk2 : k = 2 :=
    (show ∀ (g : Fin 2) (k : Fin 3), square.side g k = 4 → k = 2 by decide) x.1 k hk
  subst hk2
  have hx2 := x.2.2
  rw [hx] at hx2
  have ht0 : (t : ℝ) ≠ 0 := by
    intro h0
    apply hx2 2
    change (1 - (t : ℝ)) * (Pi.single (2 : Fin 3) 1 : Fin 3 → ℝ) 2 +
      t * (Pi.single (2 + 1 : Fin 3) 1 : Fin 3 → ℝ) 2 = 1
    rw [h0]; simp
  have ht1 : (t : ℝ) ≠ 1 := by
    intro h1
    apply hx2 0
    change (1 - (t : ℝ)) * (Pi.single (2 : Fin 3) 1 : Fin 3 → ℝ) 0 +
      t * (Pi.single (2 + 1 : Fin 3) 1 : Fin 3 → ℝ) 0 = 1
    rw [h1]; simp
  by_cases hf : x.1 = f
  · obtain ⟨g, p⟩ := x
    subst hf
    exact ⟨p, rfl⟩
  · have hs0 : (σ t : ℝ) ≠ 0 := by rw [coe_symm_eq]; intro h; apply ht1; linarith
    have hs1 : (σ t : ℝ) ≠ 1 := by rw [coe_symm_eq]; intro h; apply ht0; linarith
    refine ⟨⟨triangleEdge 2 (σ t), triangleEdge_two_ne_one _ hs0 hs1⟩, ?_⟩
    refine (realization.apply_eq_iff _ _).2 (Relation.EqvGen.rel _ _
      ⟨f, x.1, 2, 2, σ t, fun h => hf (congrArg Prod.fst h).symm,
        (show ∀ g h : Fin 2, square.side g 2 = square.side h 2 by decide) f x.1,
        rfl, rfl, rfl, ?_⟩)
    rw [symm_symm]; exact hx

/-- The two ideal triangles of the square meet exactly in the diagonal: they share one side, the
arc of the triangulation, and nothing else.
See more: fomin-shapiro-thurston-triangulated-surfaces, Definition 2.6, prose.
Catalogue: qt-def-ideal-triangle-of-an-ideal-triangulation. -/
theorem idealTriangle_inter : realization.idealTriangle 0 ∩ realization.idealTriangle 1 =
    realization.edge 4 := by
  refine Subset.antisymm ?_ fun z hz =>
    ⟨edge_diagonal_subset_idealTriangle 0 hz, edge_diagonal_subset_idealTriangle 1 hz⟩
  rintro z ⟨⟨p, rfl⟩, ⟨q, hq⟩⟩
  rcases eq_or_onDiagonal ((realization.apply_eq_iff _ _).1 hq) with h | ⟨-, ⟨t, ht⟩⟩
  · exact ((show (1 : Fin 2) ≠ 0 by decide) (congrArg Sigma.fst h)).elim
  · exact ⟨⟨0, p⟩, rfl, 2, t, rfl, ht⟩

/-- A side that is a boundary segment lies in one ideal triangle only: the boundary segment `0`,
a side of the face `0`, does not meet the ideal triangle of the face `1`.
See more: fomin-shapiro-thurston-triangulated-surfaces, Definition 2.6, prose.
Catalogue: qt-def-ideal-triangle-of-an-ideal-triangulation. -/
theorem disjoint_edge_zero_idealTriangle_one :
    Disjoint (realization.edge 0) (realization.idealTriangle 1) := by
  rw [Set.disjoint_left]
  rintro z ⟨x, rfl, k, t, hk, hx⟩ ⟨q, hq⟩
  obtain ⟨h1, rfl⟩ := (show ∀ (g : Fin 2) (k : Fin 3), square.side g k = 0 → g = 0 ∧ k = 0 by
    decide) x.1 k hk
  rcases eq_or_onDiagonal ((realization.apply_eq_iff _ _).1 hq) with h | ⟨-, ⟨s, hs⟩⟩
  · exact ((show (1 : Fin 2) ≠ 0 by decide) ((congrArg Sigma.fst h).trans h1)).elim
  · have hc := congrFun (congrArg Subtype.val (hx.symm.trans hs)) 1
    change (1 - (t : ℝ)) * (Pi.single (0 : Fin 3) 1 : Fin 3 → ℝ) 1 +
      t * (Pi.single (0 + 1 : Fin 3) 1 : Fin 3 → ℝ) 1 =
      (1 - (s : ℝ)) * (Pi.single (2 : Fin 3) 1 : Fin 3 → ℝ) 1 +
      s * (Pi.single (2 + 1 : Fin 3) 1 : Fin 3 → ℝ) 1 at hc
    have ht : (t : ℝ) = 0 := by simp at hc; rw [hc]; rfl
    apply x.2.2 0
    rw [hx]
    change (1 - (t : ℝ)) * (Pi.single (0 : Fin 3) 1 : Fin 3 → ℝ) 0 +
      t * (Pi.single (0 + 1 : Fin 3) 1 : Fin 3 → ℝ) 0 = 1
    rw [ht]; simp

end IdealTriangleExample
