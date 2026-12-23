import Canon.Topology.PiecewiseLinear.CombinatorialManifold
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Boundary

open Geometry Geometry.SimplicialComplex

noncomputable section

namespace CombinatorialManifoldAgreement

/-- The basis vector `e i` of `ι →₀ ℝ`, a vertex of the standard simplex. -/
abbrev e {ι : Type*} (i : ι) : ι →₀ ℝ := Finsupp.single i 1

/-- The basis vectors are pairwise distinct. -/
lemma e_injective {ι : Type*} : Function.Injective (e (ι := ι)) :=
  Finsupp.single_left_injective one_ne_zero

/-- A set of basis vectors is a face of `Δⁿ` exactly when it is nonempty. -/
lemma image_mem_stdSimplex {n : ℕ} (u : Finset (Fin (n + 1))) :
    u.image e ∈ (stdSimplex n).faces ↔ u.Nonempty :=
  ⟨fun ⟨_, hw, h⟩ => Finset.image_injective e_injective h ▸ hw, fun h => ⟨u, h, rfl⟩⟩

/-- Every face of `Δⁿ` is a set of basis vectors. -/
lemma exists_image_of_mem_stdSimplex {n : ℕ} {t : Finset (Fin (n + 1) →₀ ℝ)}
    (ht : t ∈ (stdSimplex n).faces) : ∃ u : Finset (Fin (n + 1)), u.image e = t :=
  let ⟨u, _, h⟩ := ht; ⟨u, h⟩

/-- A set of basis vectors is a face of `∂Δⁿ` exactly when it is nonempty and not all of them. -/
lemma image_mem_stdSimplexBoundary {n : ℕ} (u : Finset (Fin (n + 1))) :
    u.image e ∈ (stdSimplexBoundary n).faces ↔ u.Nonempty ∧ u ≠ Finset.univ :=
  ⟨fun ⟨_, hw, h⟩ => Finset.image_injective e_injective h ▸ hw, fun h => ⟨u, h, rfl⟩⟩

/-- Every face of `∂Δⁿ` is a set of basis vectors. -/
lemma exists_image_of_mem_stdSimplexBoundary {n : ℕ} {t : Finset (Fin (n + 1) →₀ ℝ)}
    (ht : t ∈ (stdSimplexBoundary n).faces) : ∃ u : Finset (Fin (n + 1)), u.image e = t :=
  let ⟨u, _, h⟩ := ht; ⟨u, h⟩

/-- A set of basis vectors lies in the boundary of `Δ²`, read in dimension `2`, exactly when it
is nonempty and not all three: it then lies on an edge, and every edge lies on the one
triangle. -/
lemma image_mem_boundary_stdSimplex_two (c : Finset (Fin 3)) :
    c.image e ∈ ((stdSimplex 2).boundary 2).faces ↔ c.Nonempty ∧ c ≠ Finset.univ := by
  constructor
  · rintro ⟨hc, u, hu, hcu, hucard, -⟩
    obtain ⟨d, rfl⟩ := exists_image_of_mem_stdSimplex hu
    rw [Finset.card_image_of_injective _ e_injective] at hucard
    rw [Finset.image_subset_image_iff e_injective] at hcu
    exact ⟨(image_mem_stdSimplex c).1 hc,
      (by decide : ∀ c d : Finset (Fin 3), c ⊆ d → d.card = 2 → c ≠ Finset.univ) c d hcu hucard⟩
  · rintro ⟨hne, hnu⟩
    obtain ⟨d, hcd, hd⟩ := (by decide : ∀ c : Finset (Fin 3), c.Nonempty → c ≠ Finset.univ →
      ∃ d : Finset (Fin 3), c ⊆ d ∧ d.card = 2) c hne hnu
    have hdne : d.Nonempty := Finset.card_pos.1 (by rw [hd]; decide)
    refine ⟨(image_mem_stdSimplex c).2 hne, d.image e, (image_mem_stdSimplex d).2 hdne,
      Finset.image_subset_image hcd, by rw [Finset.card_image_of_injective _ e_injective, hd],
      Finset.univ.image e, ⟨(image_mem_stdSimplex _).2 Finset.univ_nonempty,
        Finset.image_subset_image (Finset.subset_univ d),
        by rw [Finset.card_image_of_injective _ e_injective]; rfl⟩, ?_⟩
    rintro w ⟨hw, -, hwc⟩
    obtain ⟨f, rfl⟩ := exists_image_of_mem_stdSimplex hw
    rw [Finset.card_image_of_injective _ e_injective] at hwc
    rw [(by decide : ∀ f : Finset (Fin 3), f.card = 3 → f = Finset.univ) f hwc]

/-- The boundary of the combinatorial `2`-manifold with boundary `Δ²`, read in its dimension
`2`, is `∂Δ²`: its three edges and three vertices. -/
theorem boundary_stdSimplex_two_faces :
    ((stdSimplex 2).boundary 2).faces = (stdSimplexBoundary 2).faces := by
  ext t
  constructor
  · intro ht
    obtain ⟨c, rfl⟩ := exists_image_of_mem_stdSimplex ht.1
    exact (image_mem_stdSimplexBoundary c).2 ((image_mem_boundary_stdSimplex_two c).1 ht)
  · intro ht
    obtain ⟨c, rfl⟩ := exists_image_of_mem_stdSimplexBoundary ht
    exact (image_mem_boundary_stdSimplex_two c).2 ((image_mem_stdSimplexBoundary c).1 ht)

/-- The boundary of `Δ²` read in dimension `1` is empty: a vertex `e i` lies on the two edges
`{e i, e (i + 1)}` and `{e i, e (i + 2)}`, never on exactly one. In the right dimension `2`
the boundary of `Δ²` is `∂Δ²` (`boundary_stdSimplex_two_faces`); the argument `n` of the
boundary must be the dimension of the manifold. -/
theorem boundary_stdSimplex_two_one_faces : ((stdSimplex 2).boundary 1).faces = ∅ := by
  ext t
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨-, u, hu, -, hcard, w, -, huniq⟩
  obtain ⟨c, rfl⟩ := exists_image_of_mem_stdSimplex hu
  rw [Finset.card_image_of_injective _ e_injective] at hcard
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hcard
  have H1 : ∀ i j : Fin 3, j ≠ i →
      ({i, j} : Finset (Fin 3)).Nonempty ∧ ({i, j} : Finset (Fin 3)).card = 2 := by decide
  have H2 : ∀ i : Fin 3, i + 1 ≠ i ∧ i + 2 ≠ i ∧ ({i, i + 1} : Finset (Fin 3)) ≠ {i, i + 2} := by
    decide
  have key : ∀ j : Fin 3, j ≠ i → ({i, j} : Finset (Fin 3)).image e = w := fun j hj =>
    huniq _ ⟨(image_mem_stdSimplex _).2 (H1 i j hj).1,
      Finset.image_subset_image (by simp),
      by rw [Finset.card_image_of_injective _ e_injective]; exact (H1 i j hj).2⟩
  exact (H2 i).2.2 (Finset.image_injective e_injective
    ((key (i + 1) (H2 i).1).trans (key (i + 2) (H2 i).2.1).symm))

/-- A set of index vectors lies in the boundary of the standard realisation of an abstract complex
`P` exactly when, read in `P`, it is a face of `P` lying on an `(n-1)`-simplex of `P` that lies on
exactly one `n`-simplex of `P`. -/
lemma image_mem_boundary_onFinsupp {ι : Type*} [DecidableEq ι]
    (P : PreAbstractSimplicialComplex ι) (n : ℕ) (c : Finset ι) :
    c.image e ∈ ((onFinsupp (𝕜 := ℝ) P).boundary n).faces ↔ c ∈ P.faces ∧
      ∃ d ∈ P.faces, c ⊆ d ∧ d.card = n ∧ ∃! f, f ∈ P.faces ∧ d ⊆ f ∧ f.card = n + 1 := by
  have hmem : ∀ u : Finset ι, u.image e ∈ (onFinsupp (𝕜 := ℝ) P).faces ↔ u ∈ P.faces :=
    fun u => ⟨fun ⟨_, hw, h⟩ => Finset.image_injective e_injective h ▸ hw, fun h => ⟨u, h, rfl⟩⟩
  constructor
  · rintro ⟨hc, u, ⟨d, hd, rfl⟩, hcu, hucard, w, ⟨⟨f, hf, rfl⟩, huw, hwc⟩, huniq⟩
    rw [Finset.card_image_of_injective _ e_injective] at hucard hwc
    refine ⟨(hmem c).1 hc, d, hd, (Finset.image_subset_image_iff e_injective).1 hcu, hucard, f,
      ⟨hf, (Finset.image_subset_image_iff e_injective).1 huw, hwc⟩, ?_⟩
    rintro g ⟨hg, hdg, hgc⟩
    exact Finset.image_injective e_injective (huniq _ ⟨(hmem g).2 hg,
      Finset.image_subset_image hdg, by rw [Finset.card_image_of_injective _ e_injective, hgc]⟩)
  · rintro ⟨hc, d, hd, hcd, hdcard, f, ⟨hf, hdf, hfc⟩, huniq⟩
    refine ⟨(hmem c).2 hc, d.image e, (hmem d).2 hd, Finset.image_subset_image hcd,
      by rw [Finset.card_image_of_injective _ e_injective, hdcard], f.image e,
      ⟨(hmem f).2 hf, Finset.image_subset_image hdf,
        by rw [Finset.card_image_of_injective _ e_injective, hfc]⟩, ?_⟩
    rintro w ⟨⟨g, hg, rfl⟩, hdw, hwc⟩
    rw [Finset.card_image_of_injective _ e_injective] at hwc
    rw [huniq g ⟨hg, (Finset.image_subset_image_iff e_injective).1 hdw, hwc⟩]

/-- The square cut into two triangles by a diagonal, as an abstract complex on the four
corners `0, 1, 2, 3`: the triangles `{0, 1, 2}` and `{0, 2, 3}` and their faces; the diagonal
is the edge `{0, 2}`. -/
def squareAbstract : PreAbstractSimplicialComplex (Fin 4) where
  faces := {t | t.Nonempty ∧ (t ⊆ {0, 1, 2} ∨ t ⊆ {0, 2, 3})}
  isRelLowerSet_faces := fun _ ht =>
    ⟨ht.1, fun _ hut hu => ⟨hu, ht.2.imp (hut.trans ·) (hut.trans ·)⟩⟩

/-- The two-triangle square, realised on the four basis vectors of `ℝ⁴`. -/
abbrev square : SimplicialComplex ℝ (Fin 4 →₀ ℝ) := onFinsupp squareAbstract

/-- In the two-triangle square, read in dimension `2`, both ends of the diagonal lie in the
boundary: the corner `0` lies on the edge `{0, 1}`, which lies on the one triangle
`{0, 1, 2}`, and the corner `2` lies on the edge `{1, 2}`, on the same one triangle. -/
theorem diagonal_ends_mem_boundary_square :
    ({0} : Finset (Fin 4)).image e ∈ (square.boundary 2).faces ∧
      ({2} : Finset (Fin 4)).image e ∈ (square.boundary 2).faces := by
  have huniq : ∀ g : Finset (Fin 4), g ∈ squareAbstract.faces → ({0, 1} : Finset (Fin 4)) ⊆ g →
      g.card = 3 → g = {0, 1, 2} := by
    intro g hg
    exact (by decide : ∀ g : Finset (Fin 4), (g.Nonempty ∧ (g ⊆ {0, 1, 2} ∨ g ⊆ {0, 2, 3})) →
      ({0, 1} : Finset (Fin 4)) ⊆ g → g.card = 3 → g = {0, 1, 2}) g hg
  have huniq' : ∀ g : Finset (Fin 4), g ∈ squareAbstract.faces → ({1, 2} : Finset (Fin 4)) ⊆ g →
      g.card = 3 → g = {0, 1, 2} := by
    intro g hg
    exact (by decide : ∀ g : Finset (Fin 4), (g.Nonempty ∧ (g ⊆ {0, 1, 2} ∨ g ⊆ {0, 2, 3})) →
      ({1, 2} : Finset (Fin 4)) ⊆ g → g.card = 3 → g = {0, 1, 2}) g hg
  have htri : ({0, 1, 2} : Finset (Fin 4)) ∈ squareAbstract.faces := ⟨by decide, Or.inl le_rfl⟩
  constructor
  · refine (image_mem_boundary_onFinsupp _ 2 _).2 ⟨⟨by decide, Or.inl (by decide)⟩, {0, 1},
      ⟨by decide, Or.inl (by decide)⟩, by decide, by decide, {0, 1, 2},
      ⟨htri, by decide, by decide⟩, fun g ⟨hg, h1, h2⟩ => huniq g hg h1 h2⟩
  · refine (image_mem_boundary_onFinsupp _ 2 _).2 ⟨⟨by decide, Or.inl (by decide)⟩, {1, 2},
      ⟨by decide, Or.inl (by decide)⟩, by decide, by decide, {0, 1, 2},
      ⟨htri, by decide, by decide⟩, fun g ⟨hg, h1, h2⟩ => huniq' g hg h1 h2⟩

/-- In the two-triangle square, read in dimension `2`, the diagonal is not in the boundary: it
lies on the two triangles `{0, 1, 2}` and `{0, 2, 3}`. With `diagonal_ends_mem_boundary_square`
it shows that the boundary is not the complex of the faces all of whose vertices lie in it. -/
theorem diagonal_not_mem_boundary_square :
    ({0, 2} : Finset (Fin 4)).image e ∉ (square.boundary 2).faces := by
  rw [image_mem_boundary_onFinsupp]
  rintro ⟨-, d, -, hcd, hdc, f, -, huniq⟩
  have hd : d = {0, 2} := ((by decide : ∀ d : Finset (Fin 4), ({0, 2} : Finset (Fin 4)) ⊆ d →
    d.card = 2 → d = {0, 2}) d hcd hdc)
  subst hd
  have h1 := huniq {0, 1, 2} ⟨⟨by decide, Or.inl le_rfl⟩, by decide, by decide⟩
  have h2 := huniq {0, 2, 3} ⟨⟨by decide, Or.inr le_rfl⟩, by decide, by decide⟩
  exact absurd (h1.trans h2.symm) (by decide)

/-- A set of index vectors is a face of the standard realisation of `P` exactly when it is a
face of `P`. -/
lemma image_mem_onFinsupp {ι : Type*} [DecidableEq ι] (P : PreAbstractSimplicialComplex ι)
    (u : Finset ι) : u.image e ∈ (onFinsupp (𝕜 := ℝ) P).faces ↔ u ∈ P.faces :=
  ⟨fun ⟨_, hw, h⟩ => Finset.image_injective e_injective h ▸ hw, fun h => ⟨u, h, rfl⟩⟩

/-- A set of index vectors is a face of the link of `c.image e` in the standard realisation of
`P` exactly when, read in `P`, it is a face disjoint from `c` whose union with `c` is a face. -/
lemma image_mem_link_onFinsupp {ι : Type*} [DecidableEq ι] (P : PreAbstractSimplicialComplex ι)
    (c u : Finset ι) :
    u.image e ∈ ((onFinsupp (𝕜 := ℝ) P).link (c.image e)).faces ↔
      u ∈ P.faces ∧ Disjoint c u ∧ c ∪ u ∈ P.faces := by
  show u.image e ∈ (onFinsupp (𝕜 := ℝ) P).faces ∧ Disjoint (c.image e) (u.image e) ∧
    c.image e ∪ u.image e ∈ (onFinsupp (𝕜 := ℝ) P).faces ↔ _
  rw [← Finset.image_union, image_mem_onFinsupp, image_mem_onFinsupp,
    Finset.disjoint_image e_injective]

/-- The polyhedron of a complex whose only face is `{a}` is the point `a`. -/
lemma space_eq_single {E : Type*} [AddCommGroup E] [Module ℝ E] {K : SimplicialComplex ℝ E}
    {a : E} (hK : K.faces = {{a}}) : K.space = {a} := by
  ext x
  rw [mem_space_iff, hK]
  simp [convexHull_singleton]

/-- The polyhedron of a complex with no face is empty. -/
lemma space_eq_empty {E : Type*} [AddCommGroup E] [Module ℝ E] {K : SimplicialComplex ℝ E}
    (hK : K.faces = ∅) : K.space = ∅ := by
  ext x
  rw [mem_space_iff, hK]
  simp

/-- The PL homeomorphism between two one-point complexes. -/
def plEquivOfSingle {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {K : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ F} {a : E} {b : F}
    (hK : K.faces = {{a}}) (hL : L.faces = {{b}}) : PLEquiv K L where
  toFun _ := ⟨b, by rw [space_eq_single hL]; rfl⟩
  invFun _ := ⟨a, by rw [space_eq_single hK]; rfl⟩
  left_inv x :=
    Subtype.ext (Set.mem_singleton_iff.1 ((Set.ext_iff.1 (space_eq_single hK) x).1 x.2)).symm
  right_inv y :=
    Subtype.ext (Set.mem_singleton_iff.1 ((Set.ext_iff.1 (space_eq_single hL) y).1 y.2)).symm
  isPLMap_toFun := ⟨by rw [hK]; exact Set.finite_singleton _, K,
    by rw [hK]; exact Set.finite_singleton _, rfl,
    fun _ _ => ⟨AffineMap.const ℝ E b, fun _ _ => rfl⟩⟩
  isPLMap_invFun := ⟨by rw [hL]; exact Set.finite_singleton _, L,
    by rw [hL]; exact Set.finite_singleton _, rfl,
    fun _ _ => ⟨AffineMap.const ℝ F a, fun _ _ => rfl⟩⟩

/-- `Δ⁰` is the one vertex `e 0`. -/
lemma stdSimplex_zero_faces : (stdSimplex 0).faces = {{e (0 : Fin 1)}} := by
  ext t
  constructor
  · intro ht
    obtain ⟨c, rfl⟩ := exists_image_of_mem_stdSimplex ht
    rw [(by decide : ∀ c : Finset (Fin 1), c.Nonempty → c = {0}) c
      ((image_mem_stdSimplex c).1 ht)]
    simp
  · rintro rfl
    simpa using (image_mem_stdSimplex ({0} : Finset (Fin 1))).2 (Finset.singleton_nonempty 0)

/-- A complex with no face is no combinatorial ball: a ball has a point. -/
lemma not_isCombinatorialBall_of_faces_eq_empty {E : Type*} [AddCommGroup E] [Module ℝ E]
    {K : SimplicialComplex ℝ E} (hK : K.faces = ∅) (m : ℕ) : ¬ K.IsCombinatorialBall m := by
  rintro ⟨φ⟩
  have h1 : ({0} : Finset (Fin (m + 1))).image e ∈ (stdSimplex m).faces :=
    (image_mem_stdSimplex _).2 (Finset.singleton_nonempty 0)
  rw [Finset.image_singleton] at h1
  have hv : e (0 : Fin (m + 1)) ∈ (stdSimplex m).space := (stdSimplex m).vertices_subset_space h1
  have hx := (φ.toEquiv.symm ⟨_, hv⟩).2
  exact absurd ((Set.ext_iff.1 (space_eq_empty hK) _).1 hx) (Set.notMem_empty _)

open scoped Classical in
/-- In `Δ²` the link of an edge is the opposite vertex, a combinatorial `0`-ball. -/
lemma link_edge_stdSimplex_two (c : Finset (Fin 3)) (hc : c.card = 2) :
    ((stdSimplex 2).link (c.image e)).IsCombinatorialBall 0 := by
  obtain ⟨k, hk⟩ := (by decide : ∀ c : Finset (Fin 3), c.card = 2 → ∃ k : Fin 3,
    ∀ u : Finset (Fin 3), (u.Nonempty ∧ Disjoint c u ∧ (c ∪ u).Nonempty) ↔ u = {k}) c hc
  have hf : ((stdSimplex 2).link (c.image e)).faces = {{e k}} := by
    ext t
    constructor
    · intro ht
      obtain ⟨u, rfl⟩ := exists_image_of_mem_stdSimplex ht.1
      rw [(hk u).1 ((image_mem_link_onFinsupp ⊤ c u).1 ht)]
      simp
    · rintro rfl
      have h := (image_mem_link_onFinsupp ⊤ c {k}).2 ((hk {k}).2 rfl)
      rw [Finset.image_singleton] at h
      exact h
  exact ⟨plEquivOfSingle hf stdSimplex_zero_faces⟩

open scoped Classical in
/-- In `Δ²` the link of the triangle is empty, and so no combinatorial ball. -/
lemma link_top_stdSimplex_two (m : ℕ) :
    ¬ ((stdSimplex 2).link ((Finset.univ : Finset (Fin 3)).image e)).IsCombinatorialBall m := by
  refine not_isCombinatorialBall_of_faces_eq_empty ?_ m
  ext t
  simp only [Set.mem_empty_iff_false, iff_false]
  intro ht
  obtain ⟨u, rfl⟩ := exists_image_of_mem_stdSimplex ht.1
  exact (by decide : ∀ u : Finset (Fin 3),
    ¬ (u.Nonempty ∧ Disjoint Finset.univ u ∧ (Finset.univ ∪ u).Nonempty)) u
    ((image_mem_link_onFinsupp ⊤ _ u).1 ht)

open scoped Classical in
/-- The agreement lemma of the boundary at `Δ²` (a combinatorial `2`-manifold with boundary)
on its faces of two or three vertices: such a face lies in the boundary exactly when its link
is a combinatorial `(2 - |t|)`-ball. An edge lies on the one triangle and its link is the
opposite vertex; the triangle is not in the boundary and its link is empty. -/
theorem mem_boundary_stdSimplex_two_iff_of_two_le (t : Finset (Fin 3 →₀ ℝ)) (ht : 2 ≤ t.card) :
    t ∈ ((stdSimplex 2).boundary 2).faces ↔
      t ∈ (stdSimplex 2).faces ∧ ((stdSimplex 2).link t).IsCombinatorialBall (2 - t.card) := by
  by_cases htf : t ∈ (stdSimplex 2).faces
  · obtain ⟨c, rfl⟩ := exists_image_of_mem_stdSimplex htf
    rw [Finset.card_image_of_injective _ e_injective] at ht ⊢
    rw [image_mem_boundary_stdSimplex_two]
    rcases (by decide : ∀ c : Finset (Fin 3), 2 ≤ c.card → c.card = 2 ∨ c = Finset.univ) c ht
      with hc | rfl
    · rw [hc]
      exact ⟨fun _ => ⟨htf, link_edge_stdSimplex_two c hc⟩, fun _ =>
        (by decide : ∀ c : Finset (Fin 3), c.card = 2 → c.Nonempty ∧ c ≠ Finset.univ) c hc⟩
    · exact ⟨fun h => absurd rfl h.2, fun h => absurd h.2 (link_top_stdSimplex_two _)⟩
  · exact ⟨fun h => absurd h.1 htf, fun h => absurd h.1 htf⟩

/-- The polyhedron of a complex having a face `s` that contains every face is the convex hull
of `s`. -/
lemma space_eq_convexHull {E : Type*} [AddCommGroup E] [Module ℝ E] {K : SimplicialComplex ℝ E}
    {s : Finset E} (hs : s ∈ K.faces) (hK : ∀ t ∈ K.faces, t ⊆ s) :
    K.space = convexHull ℝ (s : Set E) := by
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨t, ht, hxt⟩ := mem_space_iff.1 hx
    exact convexHull_mono (Finset.coe_subset.2 (hK t ht)) hxt
  · exact convexHull_subset_space hs

/-- Every point of a complex spanned by one edge `{a, b}` lies on the segment from `a` to `b`. -/
lemma exists_lineMap_of_mem_edge {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    {K : SimplicialComplex ℝ E} {a b : E} (hKs : {a, b} ∈ K.faces)
    (hK : ∀ t ∈ K.faces, t ⊆ {a, b}) {x : E} (hx : x ∈ K.space) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, AffineMap.lineMap a b t = x := by
  rw [space_eq_convexHull hKs hK, Finset.coe_insert, Finset.coe_singleton, convexHull_pair,
    segment_eq_image_lineMap] at hx
  exact hx

/-- The points of the segment from `a` to `b` lie in a complex having the edge `{a, b}`. -/
lemma lineMap_mem_space_of_edge {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    {K : SimplicialComplex ℝ E} {a b : E} (hKs : {a, b} ∈ K.faces) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : AffineMap.lineMap a b t ∈ K.space :=
  convexHull_subset_space hKs (by
    rw [Finset.coe_insert, Finset.coe_singleton, convexHull_pair, segment_eq_image_lineMap]
    exact ⟨t, ht, rfl⟩)

/-- The PL homeomorphism between two finite complexes each spanned by one edge, `{a, b}` and
`{a', b'}`, given by affine maps `A`, `B` with `A a = a'`, `A b = b'`, `B a' = a`, `B b' = b`. -/
def plEquivOfEdge {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    [DecidableEq E] [DecidableEq F] {K : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ F}
    {a b : E} {a' b' : F}
    (hKs : {a, b} ∈ K.faces) (hK : ∀ t ∈ K.faces, t ⊆ {a, b}) (hKf : K.faces.Finite)
    (hLs : {a', b'} ∈ L.faces) (hL : ∀ t ∈ L.faces, t ⊆ {a', b'}) (hLf : L.faces.Finite)
    (A : E →ᵃ[ℝ] F) (B : F →ᵃ[ℝ] E) (hAa : A a = a') (hAb : A b = b') (hBa : B a' = a)
    (hBb : B b' = b) : PLEquiv K L where
  toFun x := ⟨A x, by
    obtain ⟨t, ht, hx⟩ := exists_lineMap_of_mem_edge hKs hK x.2
    rw [← hx, AffineMap.apply_lineMap, hAa, hAb]
    exact lineMap_mem_space_of_edge hLs ht⟩
  invFun y := ⟨B y, by
    obtain ⟨t, ht, hy⟩ := exists_lineMap_of_mem_edge hLs hL y.2
    rw [← hy, AffineMap.apply_lineMap, hBa, hBb]
    exact lineMap_mem_space_of_edge hKs ht⟩
  left_inv x := Subtype.ext (by
    show B (A (x : E)) = x
    obtain ⟨t, -, hx⟩ := exists_lineMap_of_mem_edge hKs hK x.2
    rw [← hx, AffineMap.apply_lineMap, AffineMap.apply_lineMap, hAa, hAb, hBa, hBb])
  right_inv y := Subtype.ext (by
    show A (B (y : F)) = y
    obtain ⟨t, -, hy⟩ := exists_lineMap_of_mem_edge hLs hL y.2
    rw [← hy, AffineMap.apply_lineMap, AffineMap.apply_lineMap, hBa, hBb, hAa, hAb])
  isPLMap_toFun := ⟨hKf, K, hKf, rfl, fun _ _ => ⟨A, fun _ _ => rfl⟩⟩
  isPLMap_invFun := ⟨hLf, L, hLf, rfl, fun _ _ => ⟨B, fun _ _ => rfl⟩⟩

/-- The standard simplex `Δⁿ` is a finite complex. -/
lemma stdSimplex_finite (n : ℕ) : (stdSimplex n).faces.Finite :=
  (Set.toFinite (⊤ : PreAbstractSimplicialComplex (Fin (n + 1))).faces).image _

/-- `Δ¹` is spanned by its one edge `{e 0, e 1}`. -/
lemma stdSimplex_one_edge : ({e 0, e 1} : Finset (Fin 2 →₀ ℝ)) ∈ (stdSimplex 1).faces ∧
    ∀ t ∈ (stdSimplex 1).faces, t ⊆ {e 0, e 1} := by
  refine ⟨by simpa using (image_mem_stdSimplex ({0, 1} : Finset (Fin 2))).2 (by decide),
    fun t ht => ?_⟩
  obtain ⟨u, rfl⟩ := exists_image_of_mem_stdSimplex ht
  have h := Finset.image_subset_image (f := e)
    ((by decide : ∀ u : Finset (Fin 2), u ⊆ {0, 1}) u)
  simpa using h

/-- In `Δ²` the link of the vertex `e i` is spanned by the opposite edge
`{e (i + 1), e (i + 2)}`. -/
lemma link_vertex_stdSimplex_two_edge (i : Fin 3) :
    ({e (i + 1), e (i + 2)} : Finset (Fin 3 →₀ ℝ)) ∈
        ((stdSimplex 2).link (({i} : Finset (Fin 3)).image e)).faces ∧
      ∀ t ∈ ((stdSimplex 2).link (({i} : Finset (Fin 3)).image e)).faces,
        t ⊆ {e (i + 1), e (i + 2)} := by
  constructor
  · have h := (image_mem_link_onFinsupp ⊤ {i} {i + 1, i + 2}).2
      ((by decide : ∀ i : Fin 3, ({i + 1, i + 2} : Finset (Fin 3)).Nonempty ∧
        Disjoint {i} ({i + 1, i + 2} : Finset (Fin 3)) ∧
        ({i} ∪ {i + 1, i + 2} : Finset (Fin 3)).Nonempty) i)
    rw [Finset.image_insert, Finset.image_singleton] at h
    exact h
  · intro t ht
    obtain ⟨u, rfl⟩ := exists_image_of_mem_stdSimplex ht.1
    have hu := ((image_mem_link_onFinsupp ⊤ {i} u).1 ht).2.1
    have h := Finset.image_subset_image (f := e)
      ((by decide : ∀ (i : Fin 3) (u : Finset (Fin 3)), Disjoint {i} u →
        u ⊆ {i + 1, i + 2}) i u hu)
    rw [Finset.image_insert, Finset.image_singleton] at h
    exact h

/-- In `Δ²` the link of every vertex is a combinatorial `1`-ball: the opposite edge, carried
onto `Δ¹` by the linear map sending `e (i + 1) ↦ e 0` and `e (i + 2) ↦ e 1`. -/
lemma link_vertex_stdSimplex_two (i : Fin 3) :
    ((stdSimplex 2).link (({i} : Finset (Fin 3)).image e)).IsCombinatorialBall 1 := by
  have hjk : i + 2 ≠ i + 1 := (by decide : ∀ i : Fin 3, i + 2 ≠ i + 1) i
  obtain ⟨hKs, hK⟩ := link_vertex_stdSimplex_two_edge i
  obtain ⟨hLs, hL⟩ := stdSimplex_one_edge
  let A : (Fin 3 →₀ ℝ) →ᵃ[ℝ] (Fin 2 →₀ ℝ) := (Finsupp.linearCombination ℝ
    (fun m : Fin 3 => if m = i + 1 then e (0 : Fin 2) else if m = i + 2 then e 1 else 0)
    ).toAffineMap
  let B : (Fin 2 →₀ ℝ) →ᵃ[ℝ] (Fin 3 →₀ ℝ) := (Finsupp.linearCombination ℝ
    (fun m : Fin 2 => if m = 0 then e (i + 1) else e (i + 2))).toAffineMap
  have hAa : A (e (i + 1)) = e 0 := by simp [A, Finsupp.linearCombination_single]
  have hAb : A (e (i + 2)) = e 1 := by simp [A, Finsupp.linearCombination_single, hjk]
  have hBa : B (e 0) = e (i + 1) := by simp [B, Finsupp.linearCombination_single]
  have hBb : B (e 1) = e (i + 2) := by simp [B, Finsupp.linearCombination_single]
  exact ⟨plEquivOfEdge hKs hK ((stdSimplex_finite 2).subset fun t ht => ht.1) hLs hL
    (stdSimplex_finite 1) A B hAa hAb hBa hBb⟩

/-- Every vertex of `Δⁿ` is a basis vector. -/
lemma exists_eq_e_of_mem_vertices {n : ℕ} {v : Fin (n + 1) →₀ ℝ}
    (hv : v ∈ (stdSimplex n).vertices) : ∃ i, v = e i := by
  obtain ⟨u', h⟩ := exists_image_of_mem_stdSimplex hv
  have hc : u'.card = 1 := by
    rw [← Finset.card_image_of_injective u' e_injective, h, Finset.card_singleton]
  obtain ⟨j, rfl⟩ := Finset.card_eq_one.1 hc
  rw [Finset.image_singleton] at h
  exact ⟨j, (Finset.singleton_inj.1 h).symm⟩

/-- `Δ²` is a combinatorial `2`-manifold with boundary: it is finite, and the link of each
vertex is a combinatorial `1`-ball. -/
theorem isCombinatorialManifoldWithBoundary_stdSimplex_two :
    (stdSimplex 2).IsCombinatorialManifoldWithBoundary 2 := by
  refine ⟨stdSimplex_finite 2, fun v hv => Or.inr ?_⟩
  obtain ⟨i, rfl⟩ := exists_eq_e_of_mem_vertices hv
  simpa using link_vertex_stdSimplex_two i

/-- The agreement lemma of the boundary at `Δ²`, a combinatorial `2`-manifold with boundary
(`isCombinatorialManifoldWithBoundary_stdSimplex_two`): a set `t` of points lies in the boundary of
`Δ²`, read in dimension `2`, exactly when it is a face whose link is a combinatorial
`(2 - |t|)`-ball (subtraction in `ℕ`, so `0` at the triangle). Vertices and edges are in the
boundary, with links the opposite edge and the opposite vertex; the triangle is not, and its link is
empty (there `2 - |t|` is `0`, the subtraction of `ℕ`). -/
theorem mem_boundary_stdSimplex_two_iff (t : Finset (Fin 3 →₀ ℝ)) :
    t ∈ ((stdSimplex 2).boundary 2).faces ↔
      t ∈ (stdSimplex 2).faces ∧ ((stdSimplex 2).link t).IsCombinatorialBall (2 - t.card) := by
  by_cases h2 : 2 ≤ t.card
  · exact mem_boundary_stdSimplex_two_iff_of_two_le t h2
  by_cases htf : t ∈ (stdSimplex 2).faces
  · obtain ⟨c, rfl⟩ := exists_image_of_mem_stdSimplex htf
    rw [Finset.card_image_of_injective _ e_injective] at h2 ⊢
    have hc : c.card = 1 := by
      have := Finset.card_pos.2 ((image_mem_stdSimplex c).1 htf)
      omega
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hc
    rw [image_mem_boundary_stdSimplex_two, Finset.card_singleton]
    exact ⟨fun _ => ⟨htf, link_vertex_stdSimplex_two i⟩, fun _ =>
      (by decide : ∀ i : Fin 3, ({i} : Finset (Fin 3)).Nonempty ∧ {i} ≠ Finset.univ) i⟩
  · exact ⟨fun h => absurd h.1 htf, fun h => absurd h.1 htf⟩

end CombinatorialManifoldAgreement
