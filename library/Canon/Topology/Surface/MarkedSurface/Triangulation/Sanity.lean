import Canon.Topology.Surface.MarkedSurface.Triangulation
import Canon.Topology.Surface.MarkedSurface.Triangulation.Widening.ExampleTorusTriangulation
import Canon.Surface.IdealTriangulation.Moves.Sanity

noncomputable section

open Set unitInterval CombinatorialTriangulation

namespace MarkedSurfaceTriangulationSanity

variable {X : Type*} [TopologicalSpace X]

/-- No edge is carried by three distinct sides. -/
theorem not_three_sides (Δ : CombinatorialTriangulation) {p q r : Δ.Face × Fin 3}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hq : Δ.side q.1 q.2 = Δ.side p.1 p.2)
    (hr : Δ.side r.1 r.2 = Δ.side p.1 p.2) : False := by
  have h := Δ.card_side (Δ.side p.1 p.2)
  have h3 := Nat.card_le_card_of_injective
    (β := {s : Δ.Face × Fin 3 // Δ.side s.1 s.2 = Δ.side p.1 p.2})
    ![⟨p, rfl⟩, ⟨q, hq⟩, ⟨r, hr⟩] (by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all [Subtype.ext_iff, eq_comm])
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at h3
  simp only [List.mem_cons, List.not_mem_nil, or_false, Nat.card_eq_fintype_card] at h
  omega

/-- The coordinates of the side `triangleEdge i t`. -/
theorem triangleEdge_apply (i j : Fin 3) (t : I) :
    (triangleEdge i t).1 j =
      (1 - t) * (Pi.single i 1 : Fin 3 → ℝ) j + t * (Pi.single (i + 1) 1 : Fin 3 → ℝ) j :=
  rfl

/-- The square: faces `(0, 1, 4)` and `(2, 3, 4)`, diagonal `4`. -/
abbrev square : CombinatorialTriangulation where
  Edge := Fin 5
  Face := Fin 2
  side T i := ![![0, 1, 4], ![2, 3, 4]] T i
  card_side e := by rw [Nat.card_eq_fintype_card]; revert e; decide

/-- The square cut along its other diagonal: faces `(1, 2, 4)` and `(3, 0, 4)`. -/
abbrev square' : CombinatorialTriangulation where
  Edge := Fin 5
  Face := Fin 2
  side T i := ![![1, 2, 4], ![3, 0, 4]] T i
  card_side e := by rw [Nat.card_eq_fintype_card]; revert e; decide

/-- The once-punctured monogon: one face with sides the boundary segment `0` and the arc `1` to the
puncture, twice. -/
abbrev monogon : CombinatorialTriangulation where
  Edge := Fin 2
  Face := Fin 1
  side _ i := ![0, 1, 1] i
  card_side e := by rw [Nat.card_eq_fintype_card]; revert e; decide

/-- The once-punctured digon: the self-folded face `(ℓ, r, r) = (0, 1, 1)` glued along the loop `0`
to the triangle `(2, 3, 0)` with boundary segments `2, 3`. -/
abbrev digon : CombinatorialTriangulation where
  Edge := Fin 4
  Face := Fin 2
  side T i := ![![0, 1, 1], ![2, 3, 0]] T i
  card_side e := by rw [Nat.card_eq_fintype_card]; revert e; decide

/-- Two triangles glued along all three sides, each with sides `(0, 1, 2)` counterclockwise: the
once-punctured torus. -/
abbrev torus : CombinatorialTriangulation where
  Edge := Fin 3
  Face := Fin 2
  side _ i := ![0, 1, 2] i
  card_side e := by rw [Nat.card_eq_fintype_card]; revert e; decide

/-- The ideal triangles of `T` cover `X`.
Catalogue: qt-def-ideal-triangle-of-an-ideal-triangulation. -/
theorem iUnion_idealTriangle {Δ : CombinatorialTriangulation} (T : Δ.IdealRealization X) :
    ⋃ f, T.idealTriangle f = univ := by
  refine eq_univ_of_forall fun z => ?_
  obtain ⟨x, rfl⟩ := T.isQuotientMap.surjective z
  exact mem_iUnion.2 ⟨x.1, x.2, rfl⟩

/-- Each side of a face lies in its ideal triangle: the edge `Δ.side f i` of `T` is contained in
the ideal triangle of `f`, even where the edge is reached from the other face carrying it.
Catalogue: qt-def-ideal-triangle-of-an-ideal-triangulation. -/
theorem edge_side_subset_idealTriangle {Δ : CombinatorialTriangulation}
    (T : Δ.IdealRealization X) (f : Δ.Face) (i : Fin 3) :
    T.edge (Δ.side f i) ⊆ T.idealTriangle f := by
  rintro z ⟨x, rfl, k, t, hk, hx⟩
  by_cases hfi : (x.1, k) = (f, i)
  · obtain ⟨g, p⟩ := x
    obtain ⟨rfl, -⟩ := Prod.mk.inj hfi
    exact ⟨p, rfl⟩
  · have hx2 := x.2.2
    rw [hx] at hx2
    have hne : ∀ k : Fin 3, k + 1 ≠ k := by decide
    have ht0 : (t : ℝ) ≠ 0 := by
      have := hx2 k
      rw [triangleEdge_apply, Pi.single_apply, Pi.single_apply, if_pos rfl, if_neg (hne k).symm]
        at this
      intro h0; apply this; rw [h0]; ring
    have ht1 : (t : ℝ) ≠ 1 := by
      have := hx2 (k + 1)
      rw [triangleEdge_apply, Pi.single_apply, Pi.single_apply, if_pos rfl, if_neg (hne k)]
        at this
      intro h1; apply this; rw [h1]; ring
    refine ⟨⟨triangleEdge i (σ t), fun j => ?_⟩, ?_⟩
    · rw [triangleEdge_apply, coe_symm_eq, Pi.single_apply, Pi.single_apply]
      by_cases hji : j = i
      · rw [if_pos hji, if_neg (by rw [hji]; exact (hne i).symm)]
        intro h; apply ht1; linarith
      · by_cases hji' : j = i + 1
        · rw [if_neg hji, if_pos hji']
          intro h; apply ht0; linarith
        · rw [if_neg hji, if_neg hji']; norm_num
    · refine (T.apply_eq_iff _ _).2 (Relation.EqvGen.rel _ _ ⟨f, x.1, i, k, σ t, Ne.symm hfi,
        hk.symm, rfl, rfl, rfl, ?_⟩)
      rw [symm_symm]; exact hx

/-- Two different points of the disjoint ideal triangles with the same image under a realization
both lie on glued sides: the first lies on a side of its face that shares its edge with another
side. -/
theorem exists_glued_side_of_toFun_eq {Δ : CombinatorialTriangulation} (T : Δ.IdealRealization X)
    {x y : Σ _ : Δ.Face, {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1}}
    (h : T.toFun x = T.toFun y) (hne : x ≠ y) :
    ∃ g i j t, (x.1, i) ≠ (g, j) ∧ Δ.side x.1 i = Δ.side g j ∧ x.2.1 = triangleEdge i t := by
  have key : ∀ a b, Relation.EqvGen (fun x y : Σ _ : Δ.Face,
        {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1} => ∃ f g i j t,
        (f, i) ≠ (g, j) ∧ Δ.side f i = Δ.side g j ∧ x.1 = f ∧ x.2.1 = triangleEdge i t ∧
          y.1 = g ∧ y.2.1 = triangleEdge j (σ t)) a b →
      a = b ∨ ((∃ g i j t, (a.1, i) ≠ (g, j) ∧ Δ.side a.1 i = Δ.side g j ∧
          a.2.1 = triangleEdge i t) ∧
        ∃ g i j t, (b.1, i) ≠ (g, j) ∧ Δ.side b.1 i = Δ.side g j ∧ b.2.1 = triangleEdge i t) := by
    intro a b hab
    induction hab with
    | rel a b hr =>
      obtain ⟨f, g, i, j, t, hfg, hs, rfl, ha, rfl, hb⟩ := hr
      exact Or.inr ⟨⟨b.1, i, j, t, hfg, hs, ha⟩, ⟨a.1, j, i, σ t, Ne.symm hfg, hs.symm, hb⟩⟩
    | refl a => exact Or.inl rfl
    | symm a b _ ih =>
      rcases ih with h | ⟨h1, h2⟩
      · exact Or.inl h.symm
      · exact Or.inr ⟨h2, h1⟩
    | trans a b c _ _ ih1 ih2 =>
      rcases ih1 with rfl | ⟨h1, h2⟩
      · exact ih2
      · rcases ih2 with rfl | ⟨h3, h4⟩
        · exact Or.inr ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h4⟩
  rcases key x y ((T.apply_eq_iff x y).1 h) with h' | ⟨h1, -⟩
  · exact absurd h' hne
  · exact h1

/-- Two different ideal triangles of `T` meet only along glued sides: a common point lies on an
edge that is a side of the first triangle and of another side.
Catalogue: qt-def-ideal-triangle-of-an-ideal-triangulation. -/
theorem idealTriangle_inter_subset {Δ : CombinatorialTriangulation} (T : Δ.IdealRealization X)
    {f g : Δ.Face} (hfg : f ≠ g) {z : X} (hz : z ∈ T.idealTriangle f ∩ T.idealTriangle g) :
    ∃ i, (∃ h j, (f, i) ≠ (h, j) ∧ Δ.side f i = Δ.side h j) ∧ z ∈ T.edge (Δ.side f i) := by
  obtain ⟨⟨p, rfl⟩, ⟨q, hq⟩⟩ := hz
  obtain ⟨h, i, j, t, hne, hs, hi⟩ := exists_glued_side_of_toFun_eq T (x := ⟨f, p⟩)
    (y := ⟨g, q⟩) hq.symm (fun h => hfg (congrArg Sigma.fst h))
  exact ⟨i, ⟨h, j, hne, hs⟩, ⟨f, p⟩, rfl, i, t, rfl, hi⟩

/-- The centre of the ideal triangle, with the three barycentric coordinates `1 / 3`. -/
def centre : {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1} :=
  ⟨⟨fun _ => 1 / 3, fun _ => by norm_num, by rw [Fin.sum_univ_three]; norm_num⟩,
    fun _ => by norm_num⟩

/-- An ideal triangle is a proper subset when there is another face: it does not contain the
centre of another triangle.
Catalogue: qt-def-ideal-triangle-of-an-ideal-triangulation. -/
theorem toFun_centre_notMem_idealTriangle {Δ : CombinatorialTriangulation}
    (T : Δ.IdealRealization X) {f g : Δ.Face} (hfg : f ≠ g) :
    T.toFun ⟨g, centre⟩ ∈ T.idealTriangle g ∧ T.toFun ⟨g, centre⟩ ∉ T.idealTriangle f := by
  refine ⟨⟨centre, rfl⟩, ?_⟩
  rintro ⟨p, hp⟩
  obtain ⟨h, i, j, t, -, -, hi⟩ := exists_glued_side_of_toFun_eq T (x := ⟨g, centre⟩)
    (y := ⟨f, p⟩) hp.symm (fun h => hfg (congrArg Sigma.fst h).symm)
  have h1 : (centre.1.1 : Fin 3 → ℝ) (i + 2) = (triangleEdge i t).1 (i + 2) := by
    rw [hi]
  have hne : ∀ k : Fin 3, k + 2 ≠ k ∧ k + 2 ≠ k + 1 := by decide
  have hne1 : i + 2 ≠ i := (hne i).1
  have hne2 : i + 2 ≠ i + 1 := (hne i).2
  rw [triangleEdge_apply, Pi.single_apply, Pi.single_apply, if_neg hne1, if_neg hne2] at h1
  have h2 : (centre.1.1 : Fin 3 → ℝ) (i + 2) = 1 / 3 := rfl
  rw [h2] at h1
  norm_num at h1

/-- Every combinatorial triangulation has a realization: its disjoint ideal triangles with the
sides on a common edge glued, the quotient by the gluing relation with the quotient topology. -/
def gluedRealization (Δ : CombinatorialTriangulation) :
    Δ.IdealRealization (Quot fun x y : (Σ _ : Δ.Face,
      {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1}) => ∃ f g i j t,
      (f, i) ≠ (g, j) ∧ Δ.side f i = Δ.side g j ∧ x.1 = f ∧ x.2.1 = triangleEdge i t ∧
        y.1 = g ∧ y.2.1 = triangleEdge j (σ t)) where
  toFun := ⟨Quot.mk _, continuous_quot_mk⟩
  isQuotientMap := isQuotientMap_quot_mk
  apply_eq_iff _ _ := Quot.eq

/-- The two ideal triangles of a realization of the square cover the space, are proper subsets
and meet exactly in the diagonal, the edge `4`; the square has such a realization.
Catalogue: qt-def-ideal-triangle-of-an-ideal-triangulation. -/
theorem square_idealTriangle :
    (∃ (Y : Type) (_ : TopologicalSpace Y), Nonempty (square.IdealRealization Y)) ∧
      ∀ T : square.IdealRealization X,
        T.idealTriangle 0 ∪ T.idealTriangle 1 = univ ∧
          T.idealTriangle 0 ∩ T.idealTriangle 1 = T.edge 4 ∧
          T.idealTriangle 0 ≠ univ ∧ T.idealTriangle 1 ≠ univ := by
  refine ⟨⟨_, inferInstance, ⟨gluedRealization square⟩⟩, fun T => ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [← iUnion_idealTriangle T]
    ext z
    simp only [mem_union, mem_iUnion]
    constructor
    · rintro (h | h)
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
    · rintro ⟨f, h⟩
      fin_cases f
      · exact Or.inl h
      · exact Or.inr h
  · refine Subset.antisymm (fun z hz => ?_) (fun z hz => ⟨?_, ?_⟩)
    · obtain ⟨i, ⟨h, j, hne, hs⟩, hi⟩ := idealTriangle_inter_subset T (f := 0) (g := 1)
        (by decide) hz
      have hall : ∀ (i : Fin 3) (h : Fin 2) (j : Fin 3), ((0 : Fin 2), i) ≠ (h, j) →
          square.side 0 i = square.side h j → i = 2 := by decide
      have h2 : i = 2 := hall i h j hne hs
      subst h2
      exact hi
    · exact edge_side_subset_idealTriangle T 0 2 hz
    · exact edge_side_subset_idealTriangle T 1 2 hz
  · intro h
    exact (toFun_centre_notMem_idealTriangle T (f := 0) (g := 1) (by decide)).2 (h ▸ mem_univ _)
  · intro h
    exact (toFun_centre_notMem_idealTriangle T (f := 1) (g := 0) (by decide)).2 (h ▸ mem_univ _)

/-- The midpoint of the side `i` of the ideal triangle. -/
def sideMid (i : Fin 3) : {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1} :=
  ⟨triangleEdge i ⟨1 / 2, by norm_num, by norm_num⟩, fun j => by
    rw [triangleEdge_apply]
    fin_cases i <;> fin_cases j <;> norm_num [Pi.single_apply, Fin.ext_iff, Fin.val_add]⟩

/-- A self-folded triangle: the one triangle of a realization of the once-punctured monogon is the
whole space, two of its own sides lie on the one arc `1`, and two different points of the triangle
are one point of it; such a realization exists. -/
theorem monogon_idealTriangle :
    (∃ (Y : Type) (_ : TopologicalSpace Y), Nonempty (monogon.IdealRealization Y)) ∧
      ∀ T : monogon.IdealRealization X,
        T.idealTriangle 0 = univ ∧ T.edge 0 ⊆ T.idealTriangle 0 ∧
          T.edge 1 ⊆ T.idealTriangle 0 ∧
          sideMid 1 ≠ sideMid 2 ∧ T.toFun ⟨0, sideMid 1⟩ = T.toFun ⟨0, sideMid 2⟩ ∧
          T.toFun ⟨0, sideMid 1⟩ ∈ T.edge 1 ∩ T.idealTriangle 0 := by
  refine ⟨⟨_, inferInstance, ⟨gluedRealization monogon⟩⟩, fun T => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [← iUnion_idealTriangle T]
    refine Subset.antisymm (subset_iUnion (fun f => T.idealTriangle f) 0) (iUnion_subset fun f => ?_)
    rw [show f = 0 from Subsingleton.elim (α := Fin 1) f 0]
  · exact edge_side_subset_idealTriangle T 0 0
  · exact edge_side_subset_idealTriangle T 0 1
  · intro h
    have h1 := congrArg (fun p : {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1} => p.1.1 1) h
    simp only [sideMid, triangleEdge_apply] at h1
    norm_num [Pi.single_apply, Fin.ext_iff, Fin.val_add] at h1
  · refine (T.apply_eq_iff _ _).2 (Relation.EqvGen.rel _ _
      ⟨0, 0, 1, 2, ⟨1 / 2, by norm_num, by norm_num⟩, by decide, rfl, rfl, rfl, rfl, ?_⟩)
    refine congrArg (triangleEdge 2) (Subtype.ext ?_)
    rw [coe_symm_eq]
    norm_num
  · exact ⟨⟨⟨0, sideMid 1⟩, rfl, 1, _, rfl, rfl⟩, ⟨sideMid 1, rfl⟩⟩

/-- In the once-punctured digon the self-folded triangle `0` meets the other triangle exactly in
its enclosing loop, the edge `0`, and neither triangle is the whole space. -/
theorem digon_idealTriangle :
    (∃ (Y : Type) (_ : TopologicalSpace Y), Nonempty (digon.IdealRealization Y)) ∧
      ∀ T : digon.IdealRealization X,
        T.idealTriangle 1 ∩ T.idealTriangle 0 = T.edge 0 ∧
          T.idealTriangle 0 ≠ univ ∧ T.idealTriangle 1 ≠ univ := by
  refine ⟨⟨_, inferInstance, ⟨gluedRealization digon⟩⟩, fun T => ⟨?_, ?_, ?_⟩⟩
  · refine Subset.antisymm (fun z hz => ?_) (fun z hz => ⟨?_, ?_⟩)
    · obtain ⟨i, ⟨h, j, hne, hs⟩, hi⟩ := idealTriangle_inter_subset T (f := 1) (g := 0)
        (by decide) hz
      have hall : ∀ (i : Fin 3) (h : Fin 2) (j : Fin 3), ((1 : Fin 2), i) ≠ (h, j) →
          digon.side 1 i = digon.side h j → i = 2 := by decide
      have h2 : i = 2 := hall i h j hne hs
      subst h2
      exact hi
    · exact edge_side_subset_idealTriangle T 1 2 hz
    · exact edge_side_subset_idealTriangle T 0 0 hz
  · intro h
    exact (toFun_centre_notMem_idealTriangle T (f := 0) (g := 1) (by decide)).2 (h ▸ mem_univ _)
  · intro h
    exact (toFun_centre_notMem_idealTriangle T (f := 1) (g := 0) (by decide)).2 (h ▸ mem_univ _)

open PuncturedTorusExample in
/-- A bordered surface with marked points: the torus with one marked point `(1, 1)` is cut by its
three arcs into two triangles, which cover it away from that point, are different, and meet along
all three of their sides. -/
theorem puncturedTorus_idealTriangle :
    torusRealization.idealTriangle 0 ∪ torusRealization.idealTriangle 1 = univ ∧
      (∀ f, torusRealization.idealTriangle f ≠ univ) ∧
      torusRealization.idealTriangle 0 ∩ torusRealization.idealTriangle 1 =
        ⋃ e : Fin 3, torusRealization.edge e := by
  refine ⟨?_, fun f h => ?_, Subset.antisymm (fun z hz => ?_) (iUnion_subset fun e z hz => ⟨?_, ?_⟩)⟩
  · rw [← iUnion_idealTriangle torusRealization]
    ext z
    simp only [mem_union, mem_iUnion]
    constructor
    · rintro (h | h)
      exacts [⟨0, h⟩, ⟨1, h⟩]
    · rintro ⟨f, h⟩
      fin_cases f
      exacts [Or.inl h, Or.inr h]
  · have hne : ∀ f : Fin 2, f ≠ f + 1 := by decide
    exact (toFun_centre_notMem_idealTriangle torusRealization (f := f) (g := f + 1)
      (hne f)).2 (h ▸ mem_univ _)
  · obtain ⟨i, -, hi⟩ := idealTriangle_inter_subset torusRealization (f := 0) (g := 1)
      (by decide) hz
    exact mem_iUnion.2 ⟨_, hi⟩
  · exact edge_side_subset_idealTriangle torusRealization 0 e hz
  · exact edge_side_subset_idealTriangle torusRealization 1 e hz

/-- The two models of the ideal triangle agree. -/
def triangleHomeo :
    {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1} ≃ₜ Surface.idealTriangle where
  toFun p := ⟨p.1.1, p.1.2, p.2⟩
  invFun x := ⟨⟨x.1, x.2.1⟩, x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- The gluing of a realization is the gluing of sides of ideal triangles. -/
theorem glue_iff_sideGlued (Δ : CombinatorialTriangulation)
    (x y : Σ _ : Δ.Face, {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1}) :
    (∃ f g i j t, (f, i) ≠ (g, j) ∧ Δ.side f i = Δ.side g j ∧ x.1 = f ∧
      x.2.1 = triangleEdge i t ∧ y.1 = g ∧ y.2.1 = triangleEdge j (σ t)) ↔
      Surface.SideGlued Δ.side ⟨x.1, triangleHomeo x.2⟩ ⟨y.1, triangleHomeo y.2⟩ := by
  have h1 : ∀ k : Fin 3, k + 1 ≠ k ∧ k + 2 ≠ k ∧ k + 2 ≠ k + 1 := by decide
  have hv : ∀ (k : Fin 3) (t : I), (triangleEdge k t).1 k = 1 - t ∧
      (triangleEdge k t).1 (k + 1) = t ∧ (triangleEdge k t).1 (k + 2) = 0 := fun k t => by
    obtain ⟨a, b, c⟩ := h1 k
    simp [triangleEdge_apply, a, b, c, Ne.symm a]
  constructor
  · rintro ⟨f, g, i, j, t, hne, hs, rfl, hx, rfl, hy⟩
    refine ⟨i, j, hne, hs, ?_, ?_, ?_, ?_⟩ <;>
      simp only [triangleHomeo, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk, hx, hy,
        (hv i t).1, (hv i t).2.1, (hv i t).2.2, (hv j (σ t)).1, (hv j (σ t)).2.1,
        (hv j (σ t)).2.2, coe_symm_eq, sub_sub_cancel]
  · rintro ⟨k, l, hne, hs, hp, hq, hl, hl1⟩
    change (x.2.1.1 : Fin 3 → ℝ) (k + 2) = 0 at hp
    change (y.2.1.1 : Fin 3 → ℝ) (l + 2) = 0 at hq
    change (y.2.1.1 : Fin 3 → ℝ) l = x.2.1.1 (k + 1) at hl
    change (y.2.1.1 : Fin 3 → ℝ) (l + 1) = x.2.1.1 k at hl1
    have hsum : ∀ (s : stdSimplex ℝ (Fin 3)) (k : Fin 3),
        s.1 k + s.1 (k + 1) + s.1 (k + 2) = 1 := fun s k => by
      have hs := s.2.2
      rw [Fin.sum_univ_three] at hs
      fin_cases k <;> simp <;> linarith
    have hx := hsum x.2.1 k
    refine ⟨x.1, y.1, k, l, ⟨x.2.1.1 (k + 1), x.2.1.2.1 _, ?_⟩, hne, hs, rfl, ?_, rfl, ?_⟩
    · linarith [x.2.1.2.1 k]
    · refine Subtype.ext (Surface.fin3_ext_cyclic k ?_ ?_ ?_)
      · rw [(hv k _).1]; linarith
      · rw [(hv k _).2.1]
      · rw [(hv k _).2.2, hp]
    · refine Subtype.ext (Surface.fin3_ext_cyclic l ?_ ?_ ?_)
      · rw [(hv l _).1, coe_symm_eq, hl]
        ring
      · rw [(hv l _).2.1, coe_symm_eq, hl1]
        linarith
      · rw [(hv l _).2.2, hq]

/-- The points of the side `k` of the ideal triangle. -/
theorem exists_eq_triangleEdge_iff (x : stdSimplex ℝ (Fin 3)) (k : Fin 3) :
    (∃ t, x = triangleEdge k t) ↔ x.1 (k + 2) = 0 := by
  have h1 : ∀ k : Fin 3, k + 1 ≠ k ∧ k + 2 ≠ k ∧ k + 2 ≠ k + 1 := by decide
  obtain ⟨a, b, c⟩ := h1 k
  constructor
  · rintro ⟨t, rfl⟩
    simp [triangleEdge_apply, b, c]
  · intro h
    have hs : x.1 k + x.1 (k + 1) = 1 := by
      have hs := x.2.2
      rw [Fin.sum_univ_three] at hs
      clear a b c
      fin_cases k <;> simp at h ⊢ <;> linarith
    refine ⟨⟨x.1 (k + 1), x.2.1 _, by linarith [x.2.1 k]⟩, Subtype.ext
      (Surface.fin3_ext_cyclic k ?_ ?_ ?_)⟩ <;> simp [triangleEdge_apply, a, b, c, a.symm, h]
    linarith

/-- A realization as an ideal triangulation of the space. -/
def toIdealTriangulation {Δ : CombinatorialTriangulation} (T : Δ.IdealRealization X) :
    Surface.IdealTriangulation X Δ.Face Δ.Edge :=
  have hle : Surface.SideLeTwo Δ.side := fun p q r hpq hqr => by
    by_contra! hne
    exact not_three_sides Δ hne.1 hne.2.2 hne.2.1 hpq.symm (hpq.trans hqr).symm
  { side := Δ.side
    finite_faces := inferInstance
    side_surjective := fun e => by
      by_contra! hne
      have : IsEmpty {p : Δ.Face × Fin 3 // Δ.side p.1 p.2 = e} := ⟨fun p => hne _ _ p.2⟩
      simpa [Nat.card_of_isEmpty] using Δ.card_side e
    side_le_two := hle
    toHomeomorph := Surface.IdealRealization.homeomorphOfIsQuotientMap
      (fun p => T.toFun ⟨p.1, triangleHomeo.symm p.2⟩)
      (T.isQuotientMap.comp (Homeomorph.isQuotientMap
        { toEquiv := Equiv.sigmaCongrRight fun _ => triangleHomeo.symm.toEquiv
          continuous_toFun := continuous_sigma fun _ =>
            continuous_sigmaMk.comp triangleHomeo.symm.continuous
          continuous_invFun := continuous_sigma fun _ =>
            continuous_sigmaMk.comp triangleHomeo.continuous }))
      (fun p q => (T.apply_eq_iff _ _).trans ⟨fun h => by
          rw [← Surface.IdealRealization.quot_eq_iff hle]
          have key : ∀ a b : Σ _ : Δ.Face, {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1},
              Relation.EqvGen _ a b →
              (Quot.mk _ ⟨a.1, triangleHomeo a.2⟩ : Surface.IdealRealization Δ.side) =
                Quot.mk _ ⟨b.1, triangleHomeo b.2⟩ := fun a b hab => by
            induction hab with
            | rel a b hr => exact Quot.sound ((glue_iff_sideGlued Δ a b).1 hr)
            | refl a => rfl
            | symm a b _ ih => exact ih.symm
            | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
          exact key _ _ h,
        fun h => h.elim (fun h => h ▸ .refl _) fun h =>
          .rel _ _ ((glue_iff_sideGlued Δ _ _).2 h)⟩) }

/-- The edges of a realization. -/
theorem edgeSet_toIdealTriangulation {Δ : CombinatorialTriangulation} (T : Δ.IdealRealization X)
    (e : Δ.Edge) : (toIdealTriangulation T).edgeSet e = T.edge e := by
  ext z
  constructor
  · rintro ⟨f, k, x, hk, hx, rfl⟩
    obtain ⟨t, ht⟩ := (exists_eq_triangleEdge_iff (triangleHomeo.symm x).1 k).2 hx
    exact ⟨⟨f, triangleHomeo.symm x⟩, rfl, k, t, hk, ht⟩
  · rintro ⟨⟨f, p⟩, rfl, k, t, hk, ht⟩
    exact ⟨f, k, triangleHomeo p, hk, (exists_eq_triangleEdge_iff p.1 k).1 ⟨t, ht⟩, rfl⟩

/-- The faces of a realization. -/
theorem faceSet_toIdealTriangulation {Δ : CombinatorialTriangulation} (T : Δ.IdealRealization X)
    (f : Δ.Face) : (toIdealTriangulation T).faceSet f = T.idealTriangle f := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨triangleHomeo.symm x, rfl⟩
  · rintro ⟨p, rfl⟩
    exact ⟨triangleHomeo p, rfl⟩

/-- The notion of the library's ideal triangulations of surfaces is recovered: an ideal
triangulation `T` of `X` with the sides of `Δ` is a realization of `Δ` whose ideal triangles are
the faces of `T`. -/
theorem exists_realization_idealTriangle_eq_faceSet (Δ : CombinatorialTriangulation)
    (T : Surface.IdealTriangulation X Δ.Face Δ.Edge) (hT : T.side = Δ.side) :
    ∃ R : Δ.IdealRealization X, toIdealTriangulation R = T ∧
      ∀ f, R.idealTriangle f = T.faceSet f := by
  suffices h : ∃ R : Δ.IdealRealization X, toIdealTriangulation R = T from
    h.imp fun R hR => ⟨hR, fun f => hR ▸ (faceSet_toIdealTriangulation R f).symm⟩
  obtain ⟨s, hF, hs, hle, e⟩ := T
  obtain rfl : s = Δ.side := hT
  let m : (Σ _ : Δ.Face, {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1}) →
      Surface.IdealRealization Δ.side := fun p => Quot.mk _ ⟨p.1, triangleHomeo p.2⟩
  have hm : Topology.IsQuotientMap m := isQuotientMap_quot_mk.comp (Homeomorph.isQuotientMap
    { toEquiv := Equiv.sigmaCongrRight fun _ => triangleHomeo.toEquiv
      continuous_toFun := continuous_sigma fun _ =>
        continuous_sigmaMk.comp triangleHomeo.continuous
      continuous_invFun := continuous_sigma fun _ =>
        continuous_sigmaMk.comp triangleHomeo.symm.continuous })
  refine ⟨⟨⟨e ∘ m, e.continuous.comp hm.continuous⟩, e.isQuotientMap.comp hm, fun x y =>
    e.injective.eq_iff.trans ⟨fun h => ?_, fun h => ?_⟩⟩, ?_⟩
  · rcases (Surface.IdealRealization.quot_eq_iff hle).1 h with h | h
    · obtain ⟨f, p⟩ := x
      obtain ⟨g, q⟩ := y
      obtain ⟨rfl, h⟩ := Sigma.mk.inj h
      obtain rfl : p = q := triangleHomeo.injective (eq_of_heq h)
      exact .refl _
    · exact .rel _ _ ((glue_iff_sideGlued Δ x y).2 h)
  · induction h with
    | rel a b hr => exact Quot.sound ((glue_iff_sideGlued Δ a b).1 hr)
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
  · refine congrArg (Surface.IdealTriangulation.mk Δ.side hF hs hle) (Homeomorph.ext fun z => ?_)
    obtain ⟨f, x, rfl⟩ := Surface.IdealRealization.exists_rep z
    rfl

/-- The once-punctured monogon triangulated by its single arc has its unique face self-folded.
Catalogue: qt-def-folded-triangle. -/
theorem monogon_isSelfFolded : monogon.IsSelfFolded 0 := ⟨1, 2, by decide, rfl⟩

/-- Neither triangle of the square is self-folded.
Catalogue: qt-def-folded-triangle. -/
theorem square_not_isSelfFolded (f : Fin 2) : ¬square.IsSelfFolded f := by
  unfold CombinatorialTriangulation.IsSelfFolded; revert f; decide

/-- A face is self-folded iff one of its half-edges lies on a loop of the dual fat graph.
Catalogue: qt-def-ribbon-graph-fat-graph-dual-to-an-ideal-triangulation. -/
theorem isSelfFolded_iff_exists_isDualLoop (Δ : CombinatorialTriangulation) (f : Δ.Face) :
    Δ.IsSelfFolded f ↔ ∃ i, Δ.IsDualLoop (f, i) := by
  constructor
  · rintro ⟨i, j, hij, h⟩
    have hex : ∃ q : Δ.Face × Fin 3, q ≠ (f, i) ∧ Δ.side q.1 q.2 = Δ.side f i :=
      ⟨(f, j), by simp [hij.symm], h.symm⟩
    have hq := hex.choose_spec
    have hd : Δ.dualPairing (f, i) = hex.choose := by rw [dualPairing, dif_pos hex]
    refine ⟨i, ?_⟩
    show Δ.dualPairing (f, i) ≠ (f, i) ∧ (Δ.dualPairing (f, i)).1 = f
    rw [hd]
    refine ⟨hq.1, ?_⟩
    · by_contra hf
      exact not_three_sides Δ (p := (f, i)) (q := (f, j)) (r := hex.choose)
        (by simp [hij]) (Ne.symm hq.1) (fun h' => hf (by rw [← h'])) h.symm hq.2
  · rintro ⟨i, hne, hf⟩
    change Δ.dualPairing (f, i) ≠ (f, i) at hne
    change (Δ.dualPairing (f, i)).1 = f at hf
    by_cases hex : ∃ q : Δ.Face × Fin 3, q ≠ (f, i) ∧ Δ.side q.1 q.2 = Δ.side f i
    · have hq := hex.choose_spec
      have hd : Δ.dualPairing (f, i) = hex.choose := by rw [dualPairing, dif_pos hex]
      rw [hd] at hf
      generalize hex.choose = q at hf hq
      obtain ⟨g, k⟩ := q
      simp only at hf
      subst hf
      exact ⟨k, i, fun h => hq.1 (by rw [h]), hq.2⟩
    · exact absurd (by rw [dualPairing, dif_neg hex]) hne

/-- The edge pairing of the dual fat graph is an involution.
Catalogue: qt-def-ribbon-graph-fat-graph-dual-to-an-ideal-triangulation. -/
theorem dualPairing_dualPairing (Δ : CombinatorialTriangulation) (p : Δ.Face × Fin 3) :
    Δ.dualPairing (Δ.dualPairing p) = p := by
  by_cases hex : ∃ q : Δ.Face × Fin 3, q ≠ p ∧ Δ.side q.1 q.2 = Δ.side p.1 p.2
  · have hq := hex.choose_spec
    have h1 : Δ.dualPairing p = hex.choose := by rw [dualPairing, dif_pos hex]
    have hex' : ∃ r : Δ.Face × Fin 3, r ≠ hex.choose ∧
        Δ.side r.1 r.2 = Δ.side hex.choose.1 hex.choose.2 := ⟨p, Ne.symm hq.1, hq.2.symm⟩
    have hr := hex'.choose_spec
    have h2 : Δ.dualPairing hex.choose = hex'.choose := by rw [dualPairing, dif_pos hex']
    rw [h1, h2]
    by_contra hrp
    exact not_three_sides Δ (Ne.symm hq.1) (Ne.symm hrp) (Ne.symm hr.1) hq.2 (hr.2.trans hq.2)
  · have h1 : Δ.dualPairing p = p := by rw [dualPairing, dif_neg hex]
    rw [h1, h1]

/-- The partner of a side under the edge pairing of the dual fat graph lies on the same edge.
Catalogue: qt-def-ribbon-graph-fat-graph-dual-to-an-ideal-triangulation. -/
theorem side_dualPairing (Δ : CombinatorialTriangulation) (p : Δ.Face × Fin 3) :
    Δ.side (Δ.dualPairing p).1 (Δ.dualPairing p).2 = Δ.side p.1 p.2 := by
  by_cases hex : ∃ q : Δ.Face × Fin 3, q ≠ p ∧ Δ.side q.1 q.2 = Δ.side p.1 p.2
  · have h1 : Δ.dualPairing p = hex.choose := by rw [dualPairing, dif_pos hex]
    rw [h1]
    exact hex.choose_spec.2
  · have h1 : Δ.dualPairing p = p := by rw [dualPairing, dif_neg hex]
    rw [h1]

/-- The edge pairing is determined by the triangulation: when another side lies on the edge of
the side `p`, it is the partner of `p`, whatever choice the definition makes.
Catalogue: qt-def-ribbon-graph-fat-graph-dual-to-an-ideal-triangulation. -/
theorem dualPairing_eq_of_ne (Δ : CombinatorialTriangulation) {p q : Δ.Face × Fin 3}
    (hne : q ≠ p) (h : Δ.side q.1 q.2 = Δ.side p.1 p.2) : Δ.dualPairing p = q := by
  have hex : ∃ r : Δ.Face × Fin 3, r ≠ p ∧ Δ.side r.1 r.2 = Δ.side p.1 p.2 := ⟨q, hne, h⟩
  have h1 : Δ.dualPairing p = hex.choose := by rw [dualPairing, dif_pos hex]
  rw [h1]
  by_contra hc
  exact not_three_sides Δ (p := p) (q := q) (r := hex.choose) (Ne.symm hne)
    (Ne.symm hex.choose_spec.1) (fun h' => hc h'.symm) h hex.choose_spec.2

/-- A side is its own partner exactly when it is the only side on its edge: the half-edges of
the dual fat graph that end on the boundary are the fixed points of the pairing.
Catalogue: qt-def-ribbon-graph-fat-graph-dual-to-an-ideal-triangulation. -/
theorem dualPairing_eq_self_iff (Δ : CombinatorialTriangulation) (p : Δ.Face × Fin 3) :
    Δ.dualPairing p = p ↔ ∀ q : Δ.Face × Fin 3, Δ.side q.1 q.2 = Δ.side p.1 p.2 → q = p := by
  constructor
  · intro h q hq
    by_contra hne
    exact hne ((dualPairing_eq_of_ne Δ hne hq).symm.trans h)
  · intro h
    exact h _ (side_dualPairing Δ p)

/-- The pairing in the square: the two sides of the diagonal `4`, the side `2` of each face, are
partners, and the four sides on the boundary are fixed.
Catalogue: qt-def-ribbon-graph-fat-graph-dual-to-an-ideal-triangulation. -/
theorem square_dualPairing :
    square.dualPairing (0, 2) = (1, 2) ∧ square.dualPairing (1, 2) = (0, 2) ∧
      ∀ (f : Fin 2) (k : Fin 3), k ≠ 2 → square.dualPairing (f, k) = (f, k) := by
  refine ⟨dualPairing_eq_of_ne square (by decide) rfl, dualPairing_eq_of_ne square (by decide) rfl,
    fun f k hk => (dualPairing_eq_self_iff square (f, k)).2 ?_⟩
  revert f k
  decide

/-- The pairing in the once-punctured monogon and in the once-punctured torus: the two sides of
the folded arc of the monogon are partners, a loop of the dual fat graph, and in the torus the
side `k` of one triangle is the partner of the side `k` of the other.
Catalogue: qt-def-ribbon-graph-fat-graph-dual-to-an-ideal-triangulation. -/
theorem monogon_torus_dualPairing :
    monogon.dualPairing (0, 1) = (0, 2) ∧ monogon.dualPairing (0, 0) = (0, 0) ∧
      ∀ k : Fin 3, torus.dualPairing (0, k) = (1, k) ∧ torus.dualPairing (1, k) = (0, k) := by
  refine ⟨dualPairing_eq_of_ne monogon (by decide) rfl,
    (dualPairing_eq_self_iff monogon (0, 0)).2 (by decide), fun k => ⟨?_, ?_⟩⟩
  · exact dualPairing_eq_of_ne torus (by simp) rfl
  · exact dualPairing_eq_of_ne torus (by simp) rfl

/-- A half-edge of the dual fat graph lies on a loop exactly when another side of its own triangle
lies on the same edge: the dual edge then leaves and enters the vertex of that triangle.
Catalogue: qt-def-ribbon-graph-fat-graph-dual-to-an-ideal-triangulation. -/
theorem isDualLoop_iff (Δ : CombinatorialTriangulation) (f : Δ.Face) (i : Fin 3) :
    Δ.IsDualLoop (f, i) ↔ ∃ j, j ≠ i ∧ Δ.side f j = Δ.side f i := by
  constructor
  · rintro ⟨hne, hf⟩
    change Δ.dualPairing (f, i) ≠ (f, i) at hne
    change (Δ.dualPairing (f, i)).1 = f at hf
    have hs := side_dualPairing Δ (f, i)
    rw [hf] at hs
    exact ⟨(Δ.dualPairing (f, i)).2, fun h => hne (Prod.ext hf h), hs⟩
  · rintro ⟨j, hj, h⟩
    have hd : Δ.dualPairing (f, i) = (f, j) := dualPairing_eq_of_ne Δ (by simp [hj]) h
    show Δ.dualPairing (f, i) ≠ (f, i) ∧ (Δ.dualPairing (f, i)).1 = f
    rw [hd]
    exact ⟨by simp [hj], rfl⟩

/-- The dual fat graph of the square has no loop: the dual edge of the diagonal joins the two
triangles, and the four half-edges that end on the boundary are legs, not loops.
Catalogue: qt-def-ribbon-graph-fat-graph-dual-to-an-ideal-triangulation. -/
theorem square_not_isDualLoop (p : Fin 2 × Fin 3) : ¬square.IsDualLoop p := by
  obtain ⟨f, i⟩ := p
  rw [isDualLoop_iff]
  revert f i
  decide

/-- In the once-punctured monogon the two half-edges across the folded arc form a loop of the dual
fat graph, and the half-edge that ends on the boundary does not.
Catalogue: qt-def-ribbon-graph-fat-graph-dual-to-an-ideal-triangulation. -/
theorem monogon_isDualLoop :
    monogon.IsDualLoop (0, 1) ∧ monogon.IsDualLoop (0, 2) ∧ ¬monogon.IsDualLoop (0, 0) := by
  refine ⟨(isDualLoop_iff monogon 0 1).2 ⟨2, by decide, rfl⟩,
    (isDualLoop_iff monogon 0 2).2 ⟨1, by decide, rfl⟩, fun h => ?_⟩
  obtain ⟨j, hj, h⟩ := (isDualLoop_iff monogon 0 0).1 h
  revert j
  decide

/-- In the once-punctured digon the only loop of the dual fat graph is the one across the folded
arc: the half-edges `1` and `2` of the self-folded face. The dual edge of the enclosing loop `0`
joins the two triangles and is no loop.
Catalogue: qt-def-ribbon-graph-fat-graph-dual-to-an-ideal-triangulation. -/
theorem digon_isDualLoop (p : Fin 2 × Fin 3) :
    digon.IsDualLoop p ↔ p = (0, 1) ∨ p = (0, 2) := by
  obtain ⟨f, i⟩ := p
  rw [isDualLoop_iff]
  revert f i
  decide

/-- The dual fat graph of the once-punctured torus, the theta graph, has no loop: each of its
three edges joins the two triangles.
Catalogue: qt-def-ribbon-graph-fat-graph-dual-to-an-ideal-triangulation. -/
theorem torus_not_isDualLoop (p : Fin 2 × Fin 3) : ¬torus.IsDualLoop p := by
  obtain ⟨f, i⟩ := p
  rw [isDualLoop_iff]
  revert f i
  decide

/-- In the dual fat graph the two ends of a loop are both loop ends at one vertex, and they are
different half-edges: a loop contributes two half-edges to the three at its vertex. -/
theorem IsDualLoop.other_end (Δ : CombinatorialTriangulation) {p : Δ.Face × Fin 3}
    (h : Δ.IsDualLoop p) :
    Δ.dualPairing p ≠ p ∧ (Δ.dualPairing p).1 = p.1 ∧ Δ.IsDualLoop (Δ.dualPairing p) := by
  obtain ⟨hne, hf⟩ := h
  refine ⟨hne, hf, fun h' => hne ?_, ?_⟩
  · change Δ.dualPairing (Δ.dualPairing p) = Δ.dualPairing p at h'
    rwa [dualPairing_dualPairing, eq_comm] at h'
  · change (Δ.dualPairing (Δ.dualPairing p)).1 = (Δ.dualPairing p).1
    rw [dualPairing_dualPairing]
    exact hf.symm

/-- A vertex of the dual fat graph never carries three loop ends: at least one of its three
half-edges leads to another triangle or to the boundary. -/
theorem exists_not_isDualLoop (Δ : CombinatorialTriangulation) (f : Δ.Face) :
    ∃ i, ¬Δ.IsDualLoop (f, i) := by
  by_contra h
  push Not at h
  obtain ⟨j, hj, hs⟩ := (isDualLoop_iff Δ f 0).1 (h 0)
  obtain ⟨k, hk⟩ : ∃ k : Fin 3, k ≠ 0 ∧ k ≠ j :=
    (by decide : ∀ j : Fin 3, ∃ k, k ≠ 0 ∧ k ≠ j) j
  obtain ⟨l, hl, hs'⟩ := (isDualLoop_iff Δ f k).1 (h k)
  have hl' : l = 0 ∨ l = j :=
    (by decide : ∀ j k l : Fin 3, j ≠ 0 → k ≠ 0 ∧ k ≠ j → l ≠ k → l = 0 ∨ l = j) j k l hj hk hl
  have hks : Δ.side f k = Δ.side f 0 := by
    rcases hl' with rfl | rfl
    · exact hs'.symm
    · exact hs'.symm.trans hs
  exact not_three_sides Δ (p := (f, 0)) (q := (f, j)) (r := (f, k)) (by simp [hj.symm])
    (by simp [hk.1.symm]) (by simp [hk.2.symm]) hs hks

/-- The cyclic order at a vertex follows the sides around their triangle: the side after the side
`i` starts at the corner at which the side `i` ends, the standard triangle being run through in
the order of its corners `0, 1, 2`. -/
theorem triangleEdge_dualRotation (Δ : CombinatorialTriangulation) (f : Δ.Face) (i : Fin 3) :
    triangleEdge i 1 = triangleEdge (Δ.dualRotation (f, i)).2 0 := by
  apply Subtype.ext
  funext j
  rw [triangleEdge_apply, triangleEdge_apply]
  simp [dualRotation]

/-- The rotation of the dual fat graph turns counterclockwise around each triangle of the
square: in the triangle with the sides `0`, `1`, `4` in this order, the side `0` is followed by
`1`, then by `4`, then again by `0`, and in the other triangle `2`, `3`, `4` follow one another.
Catalogue: qt-def-ribbon-graph-fat-graph-dual-to-an-ideal-triangulation. -/
theorem square_side_dualRotation :
    (fun k => square.side 0 (square.dualRotation (0, k)).2) = ![1, 4, 0] ∧
      (fun k => square.side 1 (square.dualRotation (1, k)).2) = ![3, 4, 2] ∧
      ∀ f k, (square.dualRotation (f, k)).1 = f := by
  decide

/-- The rotation after the pairing in the square: the partner of the side `2` of one triangle,
the side `2` of the other one on the diagonal, is followed counterclockwise by the side `0` of
that other triangle.
Catalogue: qt-def-ribbon-graph-fat-graph-dual-to-an-ideal-triangulation. -/
theorem square_dualRotation_dualPairing :
    square.dualRotation (square.dualPairing (0, 2)) = (1, 0) ∧
      square.dualRotation (square.dualPairing (1, 2)) = (0, 0) := by
  rw [square_dualPairing.1, square_dualPairing.2.1]
  exact ⟨rfl, rfl⟩

/-- Flipping the diagonal of the square gives the square cut along its other diagonal.
Catalogue: qt-con-diagonal-exchange-flip-of-an-ideal-triangulation. -/
theorem square_flip (h : Fin 2) (k : Fin 3) :
    (square.flip 0 1 2 2).side h k = square'.side h k := by
  fin_cases h <;> fin_cases k <;> rfl

/-- Flipping the diagonal of the square twice gives back the square, its two faces exchanged.
Catalogue: qt-con-diagonal-exchange-flip-of-an-ideal-triangulation. -/
theorem square_flip_flip (h : Fin 2) (k : Fin 3) :
    letI : DecidableEq (square.flip 0 1 2 2).Face := inferInstanceAs (DecidableEq (Fin 2))
    ((square.flip 0 1 2 2).flip (0 : Fin 2) (1 : Fin 2) 2 2).side h k = square.side (1 - h) k := by
  fin_cases h <;> fin_cases k <;> rfl

/-- The exchange of sides for the flip of the diagonal of the square turns the four outer sides
of the quadrilateral by one step and keeps the two sides of the diagonal. -/
theorem square_flipSides (h : Fin 2) (k : Fin 3) :
    square.flipSides 0 1 2 2 (h, k) =
      ![![((0 : Fin 2), (1 : Fin 3)), (1, 0), (0, 2)], ![(1, 1), (0, 0), (1, 2)]] h k := by
  revert h k
  decide

/-- The exchange of sides for a flip keeps the two sides of the flipped edge in place. -/
theorem flipSides_apply_self (Δ : CombinatorialTriangulation) [DecidableEq Δ.Face] {f g : Δ.Face}
    (hfg : f ≠ g) (i j : Fin 3) :
    Δ.flipSides f g i j (f, i) = (f, i) ∧ Δ.flipSides f g i j (g, j) = (g, j) := by
  have h1 : ∀ k : Fin 3, k ≠ k + 1 ∧ k ≠ k + 2 := by decide
  have hf1 : (f, i) ≠ (f, i + 1) := fun h => (h1 i).1 (Prod.mk.inj h).2
  have hf2 : (f, i) ≠ (f, i + 2) := fun h => (h1 i).2 (Prod.mk.inj h).2
  have hg1 : (g, j) ≠ (g, j + 1) := fun h => (h1 j).1 (Prod.mk.inj h).2
  have hg2 : (g, j) ≠ (g, j + 2) := fun h => (h1 j).2 (Prod.mk.inj h).2
  have hfg' : ∀ a b : Fin 3, (f, a) ≠ (g, b) := fun a b h => hfg (Prod.mk.inj h).1
  constructor
  · rw [flipSides, Equiv.trans_apply, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hf1 hf2,
      Equiv.swap_apply_of_ne_of_ne hf1 (hfg' _ _), Equiv.swap_apply_of_ne_of_ne hf1 (hfg' _ _)]
  · rw [flipSides, Equiv.trans_apply, Equiv.trans_apply,
      Equiv.swap_apply_of_ne_of_ne (hfg' _ _).symm (hfg' _ _).symm,
      Equiv.swap_apply_of_ne_of_ne (hfg' _ _).symm hg1,
      Equiv.swap_apply_of_ne_of_ne (hfg' _ _).symm hg2]

/-- The folded side of a self-folded triangle cannot be flipped.
Catalogue: qt-con-diagonal-exchange-flip-of-an-ideal-triangulation. -/
theorem not_isFlip_of_folded {Δ : CombinatorialTriangulation} [DecidableEq Δ.Face]
    (T : Δ.IdealRealization X) {f : Δ.Face} {i j : Fin 3} (hij : i ≠ j)
    (h : Δ.side f i = Δ.side f j) {f' g' : Δ.Face} {i' j' : Fin 3}
    (T' : (Δ.flip f' g' i' j').IdealRealization X) (he : Δ.side f' i' = Δ.side f i) :
    ¬T.IsFlip T' := by
  rintro ⟨hfg, hs, -⟩
  by_cases hf : f' = f
  · subst hf
    exact not_three_sides Δ (p := (f', i)) (q := (f', j)) (r := (g', j')) (by simp [hij])
      (by simp [hfg]) (by simp [hfg]) h.symm (hs.symm.trans he)
  · exact not_three_sides Δ (p := (f, i)) (q := (f, j)) (r := (f', i')) (by simp [hij])
      (by simp [Ne.symm hf]) (by simp [Ne.symm hf]) h.symm he

/-- The sides after a flip. -/
theorem flip_side_eq_flipSide (Δ : CombinatorialTriangulation) [DecidableEq Δ.Face] {f g : Δ.Face}
    (hfg : f ≠ g) (i j : Fin 3) : (Δ.flip f g i j).side = Surface.flipSide Δ.side f i g j := by
  have h1 : ∀ i : Fin 3, i + 1 ≠ i + 2 := by decide
  have hp : Δ.flipSides f g i j = Surface.DiagonalExchange.perm f i g j := by
    refine Equiv.ext fun p => ?_
    by_cases p1 : p = (f, i + 1)
    · rw [p1, Surface.DiagonalExchange.perm_fst_add_one i j hfg]
      simp [flipSides, Equiv.swap_apply_def, hfg, (h1 i).symm]
    by_cases p2 : p = (f, i + 2)
    · rw [p2, Surface.DiagonalExchange.perm_fst_add_two i j hfg]
      simp [flipSides, Equiv.swap_apply_def, hfg.symm, h1 j]
    by_cases p3 : p = (g, j + 1)
    · rw [p3, Surface.DiagonalExchange.perm_snd_add_one i j hfg]
      simp [flipSides, Equiv.swap_apply_def, hfg.symm]
    by_cases p4 : p = (g, j + 2)
    · rw [p4, Surface.DiagonalExchange.perm_snd_add_two i j]
      simp [flipSides, Equiv.swap_apply_def, hfg.symm, (h1 j).symm]
    · rw [Surface.DiagonalExchange.perm_of_ne i j p1 p2 p3 p4]
      simp [flipSides, Equiv.swap_apply_def, p1, p2, p3, p4]
  funext h k
  rw [Surface.DiagonalExchange.flipSide_eq (p := (h, k)) i j Δ.side hfg, ← hp]
  rfl

/-- The flips of the library's ideal triangulations are recovered: a flip at a common side of two
different triangles is a diagonal exchange that keeps the maps of the other triangles. -/
theorem isFlip_iff_isDiagonalExchange {Δ : CombinatorialTriangulation} [DecidableEq Δ.Face]
    (T : Δ.IdealRealization X) {f g : Δ.Face} {i j : Fin 3} (hfg : f ≠ g)
    (T' : (Δ.flip f g i j).IdealRealization X) :
    T.IsFlip T' ↔
      (toIdealTriangulation T).IsDiagonalExchange
        (toIdealTriangulation (Δ := Δ.flip f g i j) T') f i g j ∧
      ∀ h : Δ.Face, h ≠ f → h ≠ g → ∀ p, T'.toFun ⟨h, p⟩ = T.toFun ⟨h, p⟩ := by
  have he' (e : Δ.Edge) : (toIdealTriangulation (Δ := Δ.flip f g i j) T').edgeSet e = T'.edge e :=
    edgeSet_toIdealTriangulation T' e
  have hf' (h : Δ.Face) :
      (toIdealTriangulation (Δ := Δ.flip f g i j) T').faceSet h = T'.idealTriangle h :=
    faceSet_toIdealTriangulation T' h
  constructor
  · rintro ⟨-, hs, hh, hed, hu, h1, h2⟩
    refine ⟨⟨fun h => hfg (congrArg Prod.fst h), hs, flip_side_eq_flipSide Δ hfg i j, fun e hne => ?_,
      fun h => absurd h hfg, fun _ => ⟨?_, fun ε hε => ?_, fun ε hε => ?_⟩⟩, hh⟩
    · rw [edgeSet_toIdealTriangulation]
      exact (he' e).trans (hed e hne)
    · rw [faceSet_toIdealTriangulation, faceSet_toIdealTriangulation, ← hu]
      refine (he' _).trans_subset (subset_union_of_subset_left ?_ _)
      have hd : (Δ.flip f g i j).side f i = Δ.side f i :=
        congrArg (fun q : Δ.Face × Fin 3 => Δ.side q.1 q.2) (flipSides_apply_self Δ hfg i j).1
      exact (congrArg T'.edge hd).symm.trans_subset (edge_side_subset_idealTriangle T' f i)
    · obtain ⟨p, hp, hm⟩ := h1 ε hε
      exact ⟨triangleHomeo p, hp, (he' _).symm ▸ hm⟩
    · obtain ⟨p, hp, hm⟩ := h2 ε hε
      exact ⟨triangleHomeo p, hp, (he' _).symm ▸ hm⟩
  · rintro ⟨h, hh⟩
    obtain ⟨-, h1, h2⟩ := h.2.2.2.2.2 hfg
    refine ⟨hfg, h.2.1, hh, fun e hne => ?_, ?_, fun ε hε => ?_, fun ε hε => ?_⟩
    · rw [← he', ← edgeSet_toIdealTriangulation T]
      exact h.2.2.2.1 e hne
    · have key (U : Surface.IdealTriangulation X Δ.Face Δ.Edge)
          (hU : (toIdealTriangulation T).IsDiagonalExchange U f i g j) :
          U.faceSet f ∪ U.faceSet g = T.idealTriangle f ∪ T.idealTriangle g := by
        have hq := hU.inSquare hfg
        rw [← faceSet_toIdealTriangulation T, ← faceSet_toIdealTriangulation T,
          ← Surface.SquareChart.range_chart hfg hU.2.1,
          ← Surface.SquareChart.range_chart hfg hq.2.1]
        exact hq.range_eq hfg hU.2.1
      exact (congrArg₂ _ (hf' f) (hf' g)).symm.trans (key _ h)
    · obtain ⟨x, hx, hm⟩ := h1 ε hε
      exact ⟨triangleHomeo.symm x, hx, he' _ ▸ hm⟩
    · obtain ⟨x, hx, hm⟩ := h2 ε hε
      exact ⟨triangleHomeo.symm x, hx, he' _ ▸ hm⟩

/-- A flip replaces the common side of the two triangles: the new diagonal is not the old one.  On
the once-punctured torus a triangulation read in a mirror is not its flip. -/
theorem edge_ne_of_isFlip {Δ : CombinatorialTriangulation} [DecidableEq Δ.Face]
    (T : Δ.IdealRealization X) {f g : Δ.Face} {i j : Fin 3}
    (T' : (Δ.flip f g i j).IdealRealization X) (h : T.IsFlip T') :
    T'.edge (Δ.side f i) ≠ T.edge (Δ.side f i) := by
  have he := Surface.IdealTriangulationMovesSanity.edgeSet_ne_of_isDiagonalExchange
    ((isFlip_iff_isDiagonalExchange T h.1 T').1 h).1 h.1
  rw [edgeSet_toIdealTriangulation T] at he
  exact fun h' => he ((edgeSet_toIdealTriangulation T' _).trans h')

/-- Every edge between two different triangles can be flipped. -/
theorem exists_isFlip {Δ : CombinatorialTriangulation} [DecidableEq Δ.Face]
    (T : Δ.IdealRealization X) {f g : Δ.Face} {i j : Fin 3} (hfg : f ≠ g)
    (hs : Δ.side f i = Δ.side g j) :
    ∃ T' : (Δ.flip f g i j).IdealRealization X, T.IsFlip T' := by
  obtain ⟨T', hT', -⟩ := exists_realization_idealTriangle_eq_faceSet (Δ.flip f g i j)
    ((toIdealTriangulation T).diagonalExchange hfg hs) (flip_side_eq_flipSide Δ hfg i j).symm
  refine ⟨T', (isFlip_iff_isDiagonalExchange T hfg T').2 ⟨?_, fun h hf hg p => ?_⟩⟩
  · rw [hT']
    exact (toIdealTriangulation T).isDiagonalExchange_diagonalExchange hfg hs
  · have h1 := congrArg (fun U : Surface.IdealTriangulation X Δ.Face Δ.Edge =>
      U.faceMap h (triangleHomeo p)) hT'
    exact h1.trans (congrArg (toIdealTriangulation T).toHomeomorph
      (Surface.DiagonalExchange.face_of_ne hf hg _))

/-- Flipping the same edge twice, on any `Δ`, leaves it on the side `(f, i)`.
Catalogue: qt-con-diagonal-exchange-flip-of-an-ideal-triangulation. -/
theorem flip_flip_side_self (Δ : CombinatorialTriangulation) [DecidableEq Δ.Face] {f g : Δ.Face}
    (hfg : f ≠ g) (i j : Fin 3) :
    letI : DecidableEq (Δ.flip f g i j).Face := ‹DecidableEq Δ.Face›
    ((Δ.flip f g i j).flip f g i j).side f i = Δ.side f i := by
  have h1 : ∀ k : Fin 3, k ≠ k + 1 := by decide
  have h2 : ∀ k : Fin 3, k ≠ k + 2 := by decide
  have hfix : Δ.flipSides f g i j (f, i) = (f, i) := by
    have ha : ((f, i) : Δ.Face × Fin 3) ≠ (f, i + 1) := by simp [h1]
    simp only [flipSides, Equiv.trans_apply]
    rw [Equiv.swap_apply_of_ne_of_ne ha (by simp [h2]),
      Equiv.swap_apply_of_ne_of_ne ha (by simp [hfg]),
      Equiv.swap_apply_of_ne_of_ne ha (by simp [hfg])]
  change Δ.side (Δ.flipSides f g i j (Δ.flipSides f g i j (f, i))).1
    (Δ.flipSides f g i j (Δ.flipSides f g i j (f, i))).2 = _
  rw [hfix, hfix]

/-- The triangle of the once-punctured digon carries the whole digon as its puzzle piece.
Catalogue: qt-con-puzzle-piece-decomposition-of-an-ideal-triangulation. -/
theorem digon_puzzlePiece :
    digon.puzzlePiece ⟨1, by unfold CombinatorialTriangulation.IsSelfFolded; decide⟩ = univ := by
  ext f
  simp only [puzzlePiece, IsSelfFolded, mem_insert_iff, mem_ofPred_eq, mem_univ, iff_true]
  revert f; decide

/-- A triangle of the square is a puzzle piece by itself.
Catalogue: qt-con-puzzle-piece-decomposition-of-an-ideal-triangulation. -/
theorem square_puzzlePiece : square.puzzlePiece ⟨0, square_not_isSelfFolded 0⟩ = {0} := by
  ext f
  simp only [puzzlePiece, IsSelfFolded, mem_insert_iff, mem_ofPred_eq, mem_singleton_iff]
  revert f; decide

/-- In the once-punctured digon `π_T` sends the folded arc `1` to its enclosing loop `0` and fixes
every other edge. -/
theorem digon_enclosingLoop (e : Fin 4) : digon.enclosingLoop e = if e = 1 then 0 else e := by
  unfold enclosingLoop
  by_cases he : e = 1
  · subst he
    have hex : ∃ p : digon.Face × Fin 3 × Fin 3,
        p.2.1 ≠ p.2.2 ∧ digon.side p.1 p.2.1 = 1 ∧ digon.side p.1 p.2.2 = 1 :=
      ⟨(0, 1, 2), by decide⟩
    rw [dif_pos hex, if_pos rfl]
    have hp := hex.choose_spec
    generalize hex.choose = p at hp ⊢
    revert p; decide
  · rw [dif_neg (by revert e; decide), if_neg he]

/-- In the once-punctured digon the row of the folded arc `1` is the row of its enclosing loop
`0` (where Lê's face matrix has a zero row), and it is not zero: `B(1, 3) = 1`, the side `3`
following the loop `0` clockwise in the triangle `(2, 3, 0)`.
Catalogue: qt-def-signed-adjacency-matrix. -/
theorem digon_edgeSignedAdjacencyMatrix :
    digon.edgeSignedAdjacencyMatrix 1 = digon.edgeSignedAdjacencyMatrix 0 ∧
      digon.edgeSignedAdjacencyMatrix 1 3 = 1 := by
  refine ⟨funext fun b => ?_, ?_⟩ <;>
    simp only [edgeSignedAdjacencyMatrix, Matrix.of_apply, digon_enclosingLoop]
  · rfl
  · decide

/-- On the once-punctured torus (both faces `(0, 1, 2)`) the arc `1` follows the arc `0`
counterclockwise in both faces, so `B(0, 1) = -2`.
Catalogue: qt-def-signed-adjacency-matrix. -/
theorem torus_signedAdjacencyMatrix :
    torus.signedAdjacencyMatrix ⟨0, by rw [IsInteriorEdge, Nat.card_eq_fintype_card]; decide⟩
      ⟨1, by rw [IsInteriorEdge, Nat.card_eq_fintype_card]; decide⟩ = -2 := by
  have hπ (e : Fin 3) : torus.enclosingLoop e = e := by
    unfold enclosingLoop; rw [dif_neg]; revert e; decide
  simp only [signedAdjacencyMatrix, Matrix.submatrix_apply, edgeSignedAdjacencyMatrix,
    Matrix.of_apply, hπ]
  decide

end MarkedSurfaceTriangulationSanity
