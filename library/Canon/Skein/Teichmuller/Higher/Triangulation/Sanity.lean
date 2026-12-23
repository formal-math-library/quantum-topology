import Canon.Skein.Teichmuller.Higher.Triangulation
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.Geometry.Manifold.Instances.Sphere

noncomputable section

open Finset AlgebraicGeometry CategoryTheory

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

namespace TriangulationSanity

/-- The tripod: one vertex, three legs (dual to a single ideal triangle). -/
def tripod : TrivalentRibbonGraph where
  Vertex := Unit
  pair := id
  pair_involutive _ := rfl

/-- The theta graph: two vertices, the half-edges `(0, i)` and `(1, i)` paired (dual to the
two-triangle triangulation of the once-punctured torus). -/
def theta : TrivalentRibbonGraph where
  Vertex := Fin 2
  pair p := (p.1 + 1, p.2)
  pair_involutive := fun ⟨v, i⟩ => by fin_cases v <;> rfl

/-- The triangulation dual to the tripod has three edges: catches edges counted as vertices or
as pairs of legs.
Catalogue: qt-def-the-ideal-triangulation-t-dual-to-a-marked-trivalent-ribbon. -/
theorem tripod_card_edge : Nat.card tripod.dualTriangulation.Edge = 3 := by
  rw [Nat.card_eq_fintype_card]; decide

/-- Every edge dual to a leg of the tripod is a boundary edge: catches a leg counted twice.
Catalogue: qt-def-the-ideal-triangulation-t-dual-to-a-marked-trivalent-ribbon. -/
theorem tripod_not_isInteriorEdge (v : tripod.dualTriangulation.Face) (i : Fin 3) :
    ¬ tripod.dualTriangulation.IsInteriorEdge (tripod.dualTriangulation.side v i) := by
  rw [CombinatorialTriangulation.IsInteriorEdge, Nat.card_eq_fintype_card]; revert v i; decide

/-- Every edge dual to the theta graph is interior: catches edges taken as half-edges (the
pairing ignored).
Catalogue: qt-def-the-ideal-triangulation-t-dual-to-a-marked-trivalent-ribbon. -/
theorem theta_isInteriorEdge (v : theta.dualTriangulation.Face) (i : Fin 3) :
    theta.dualTriangulation.IsInteriorEdge (theta.dualTriangulation.side v i) := by
  rw [CombinatorialTriangulation.IsInteriorEdge, Nat.card_eq_fintype_card]; revert v i; decide

/-- For `W` of type `A₁` (`SL₂`), the word of `w₀` in any datum `𝐓` is `s₀`: catches a word of
an arbitrary element (the maximality of `w₀` dropped) or a non-reduced word.
Catalogue: qt-def-the-combinatorial-data-t-triangulation-vertex-choices-reduce. -/
theorem triangulationDatum_word_A1 {S : PuncturedSurface 𝓝 F}
    (d : S.TriangulationDatum (CoxeterMatrix.A 1).toCoxeterSystem) : d.word = [0] := by
  have h1 := d.length_le ((CoxeterMatrix.A 1).toCoxeterSystem.simple 0)
  have hr := d.isReduced
  rw [CoxeterSystem.length_simple] at h1
  rcases hw : d.word with _ | ⟨i, _ | ⟨j, ω⟩⟩
  · rw [hw] at h1; simp at h1
  · rw [Subsingleton.elim i 0]
  · exfalso
    rw [hw, CoxeterSystem.IsReduced, Subsingleton.elim j i, CoxeterSystem.wordProd_cons,
      CoxeterSystem.wordProd_cons, ← mul_assoc, CoxeterSystem.simple_mul_simple_self,
      one_mul] at hr
    have := (CoxeterMatrix.A 1).toCoxeterSystem.length_wordProd_le ω
    simp only [List.length_cons] at hr
    omega

/-- For the trivial Weyl group (`A₀`), every ideal triangulation and vertex choice carry a
datum, with the empty word: catches a spurious extra condition on the data.
Catalogue: qt-def-the-combinatorial-data-t-triangulation-vertex-choices-reduce. -/
theorem triangulationDatum_A0 {S : PuncturedSurface 𝓝 F} (T : S.IdealTriangulation)
    (v : T.1.Face → Fin 3) :
    ∃ d : S.TriangulationDatum (CoxeterMatrix.A 0).toCoxeterSystem,
      d.triangulation = T ∧ d.word = [] := by
  refine ⟨⟨T, v, [], by simp [CoxeterSystem.IsReduced], fun w => ?_⟩, rfl, rfl⟩
  obtain ⟨ω, rfl⟩ := (CoxeterMatrix.A 0).toCoxeterSystem.wordProd_surjective w
  rcases ω with _ | ⟨i, _⟩
  · simp
  · exact i.elim0

/-- The 3-triangulation of a triangle has `10 - 3 = 7` inner points: catches the corners kept
or the edge points dropped.
Catalogue: qt-con-parametrization-of-the-inner-vertices-of-the-m-triangulation. -/
theorem card_innerTriples_three : (innerTriples 3).card = 7 := by decide

/-- The 1-triangulation of a triangle has no inner points (its points are the three corners):
catches the corners kept.
Catalogue: qt-con-parametrization-of-the-inner-vertices-of-the-m-triangulation. -/
theorem innerTriples_one : innerTriples 1 = ∅ := by decide

/-- The inner points of the 2-triangulation are the three edge midpoints, i.e. the triples with
exactly two nonzero entries.
Catalogue: qt-con-parametrization-of-the-inner-vertices-of-the-m-triangulation. -/
theorem innerTriples_two : innerTriples 2 = {![1, 1, 0], ![1, 0, 1], ![0, 1, 1]} := by decide

/-- The quadrilateral: faces `0, 1` with sides `(0, 1, 2)` and `(0, 3, 4)`, glued along `0`. -/
abbrev quad : CombinatorialTriangulation where
  Edge := Fin 5
  Face := Fin 2
  side f i := ![![0, 1, 2], ![0, 3, 4]] f i
  card_side := by intro e; rw [Nat.card_eq_fintype_card]; revert e; decide

variable {Δ : CombinatorialTriangulation} {m : ℕ}

/-- A predicate met by no glued point has singleton classes. -/
theorem eq_of_eqvGen {P : Δ.Face × innerTriples m → Prop}
    (hP : ∀ p q, Δ.mGluing m p q → ¬P p ∧ ¬P q) {p q : Δ.Face × innerTriples m}
    (h : Relation.EqvGen (Δ.mGluing m) p q) : P p ∨ P q → p = q := by
  induction h with
  | rel x y hxy => rintro (hx | hy); exacts [((hP x y hxy).1 hx).elim, ((hP x y hxy).2 hy).elim]
  | refl x => intro; rfl
  | symm x y _ ih => intro h; exact (ih h.symm).symm
  | trans x y z _ _ ih1 ih2 =>
    rintro (hx | hz)
    · have hxy := ih1 (Or.inl hx); subst hxy; exact ih2 (Or.inl hx)
    · have hyz := ih2 (Or.inr hz); subst hyz; exact ih1 (Or.inr hz)

/-- Glued points have a vanishing coordinate, and so do all points of their class. -/
theorem zero_iff_of_eqvGen {p q : Δ.Face × innerTriples m}
    (h : Relation.EqvGen (Δ.mGluing m) p q) : (∃ k, p.2.1 k = 0) ↔ ∃ k, q.2.1 k = 0 := by
  induction h with
  | rel x y hxy =>
    obtain ⟨i, j, -, -, hi, hj, -⟩ := hxy
    exact iff_of_true ⟨_, hi⟩ ⟨_, hj⟩
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

/-- Every element of `I^m` is of exactly one of the two types: catches a vertex type with a
zero entry allowed, or an edge type that misses the points on edges.
Catalogue: qt-def-vertex-type-and-edge-type-elements-of-i-m. -/
theorem isVertexType_iff_not_isEdgeType (x : Δ.IndexSetI m) :
    x.IsVertexType ↔ ¬ x.IsEdgeType := by
  constructor
  · rintro ⟨q, hq, hq0⟩ ⟨r, hr, k, hk⟩
    obtain ⟨k', hk'⟩ := (zero_iff_of_eqvGen (Quot.eqvGen_exact (hq.trans hr.symm))).2 ⟨k, hk⟩
    exact hq0 k' hk'
  · intro h
    obtain ⟨p, hp⟩ := Quot.exists_rep x
    exact ⟨p, hp, fun k hk => h ⟨p, hp, k, hk⟩⟩

/-- Gluing reverses the diagonal: the point `(1, 2, 0)` of face `0` (on side `0`, nearer `v₁`)
is the point `(2, 1, 0)` of face `1`: catches the gluing made orientation-preserving.
Catalogue: qt-not-the-index-sets-i-m-and-j-m-reindexing-the-canonical-coordina. -/
theorem quad_glue :
    (Quot.mk _ ((0 : Fin 2), (⟨![1, 2, 0], by decide⟩ : innerTriples 3)) : quad.IndexSetI 3) =
      Quot.mk _ ((1 : Fin 2), (⟨![2, 1, 0], by decide⟩ : innerTriples 3)) :=
  Quot.sound ⟨0, 0, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- The midpoint of the diagonal of the quadrilateral lies in `J²`: catches `J` losing interior
edge points (side index off).
Catalogue: qt-not-the-index-sets-i-m-and-j-m-reindexing-the-canonical-coordina. -/
theorem quad_diagonal_mem_indexSetJ :
    (Quot.mk _ ((0 : Fin 2), (⟨![1, 1, 0], by decide⟩ : innerTriples 2)) : quad.IndexSetI 2) ∈
      quad.indexSetJ 2 := by
  refine ⟨_, rfl, fun i hi => ?_⟩
  fin_cases i
  · rw [CombinatorialTriangulation.IsInteriorEdge, Nat.card_eq_fintype_card]; decide
  all_goals exact absurd hi (by decide)

/-- The midpoint of a boundary edge of the quadrilateral is not in `J²`: catches `J = I`.
Catalogue: qt-not-the-index-sets-i-m-and-j-m-reindexing-the-canonical-coordina. -/
theorem quad_boundary_not_mem_indexSetJ :
    (Quot.mk _ ((0 : Fin 2), (⟨![0, 1, 1], by decide⟩ : innerTriples 2)) : quad.IndexSetI 2) ∉
      quad.indexSetJ 2 := by
  rintro ⟨q, hq, hJ⟩
  have hq' := eq_of_eqvGen
    (P := (· = ((0 : Fin 2), (⟨![0, 1, 1], by decide⟩ : innerTriples 2)))) ?_
    (Quot.eqvGen_exact hq) (Or.inr rfl)
  · subst hq'
    have := hJ 1 (by decide)
    revert this
    rw [CombinatorialTriangulation.IsInteriorEdge, Nat.card_eq_fintype_card]
    decide
  · rintro ⟨f, a⟩ ⟨g, b⟩ ⟨i, j, hne, hs, hi, hj, -⟩
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      dsimp only at hne hs hi
      clear hj
      revert hne hs hi; revert i j g; decide
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      dsimp only at hne hs hj
      clear hi
      revert hne hs hj; revert i j f; decide

/-- Test (FG §9.1, Example 1: `J²` is the set of internal edges): `J²` of the quadrilateral
is the midpoint of its diagonal, one point: catches `J = I` or the diagonal point not glued.
Catalogue: qt-not-the-index-sets-i-m-and-j-m-reindexing-the-canonical-coordina. -/
theorem quad_card_indexSetJ_two : Nat.card (quad.indexSetJ 2) = 1 := by
  rw [Nat.card_eq_one_iff_exists]
  refine ⟨⟨_, quad_diagonal_mem_indexSetJ⟩, ?_⟩
  rintro ⟨_, ⟨f, a, ha⟩, rfl, h⟩
  simp only [CombinatorialTriangulation.IsInteriorEdge, Nat.card_eq_fintype_card] at h
  have key : a = ![1, 1, 0] := by
    rw [innerTriples_two] at ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · rfl
    · exact absurd (h 2 (by decide)) (by fin_cases f <;> decide)
    · exact absurd (h 1 (by decide)) (by fin_cases f <;> decide)
  subst key
  refine Subtype.ext ?_
  fin_cases f
  · rfl
  · show Quot.mk _ ((1 : Fin 2), (⟨![1, 1, 0], by decide⟩ : innerTriples 2)) = Quot.mk _ _
    exact Quot.sound ⟨0, 0, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- The triangle (dual to the tripod) has all edges on the boundary, so `J²` is empty: catches
`J = I`.
Catalogue: qt-not-the-index-sets-i-m-and-j-m-reindexing-the-canonical-coordina. -/
theorem tripod_indexSetJ_two : tripod.indexSetJ 2 = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun x ⟨p, _, h⟩ => ?_
  have key : ∀ a ∈ innerTriples 2, ∃ i : Fin 3, a (i + 2) = 0 := by decide
  obtain ⟨i, hi⟩ := key p.2.1 p.2.2
  exact tripod_not_isInteriorEdge p.1 i (h i hi)

/-- The centre `(1, 1, 1)` of a face of the 3-triangulation is of vertex type: catches a vertex
type asking too much.
Catalogue: qt-def-vertex-type-and-edge-type-elements-of-i-m. -/
theorem quad_centre_isVertexType :
    CombinatorialTriangulation.IndexSetI.IsVertexType
      (Quot.mk _ ((0 : Fin 2), (⟨![1, 1, 1], by decide⟩ : innerTriples 3)) : quad.IndexSetI 3) :=
  ⟨_, rfl, by decide⟩

/-- The edge midpoint `(1, 1, 0)` is of edge type, not of vertex type: catches a vertex type
that allows points on edges.
Catalogue: qt-def-vertex-type-and-edge-type-elements-of-i-m. -/
theorem quad_midpoint_not_isVertexType :
    ¬ CombinatorialTriangulation.IndexSetI.IsVertexType
      (Quot.mk _ ((0 : Fin 2), (⟨![1, 1, 0], by decide⟩ : innerTriples 2)) : quad.IndexSetI 2) :=
  fun h => (isVertexType_iff_not_isEdgeType _).1 h ⟨_, rfl, 2, rfl⟩

/-- `Δ_n(1)` is Mathlib's standard simplex: catches a dropped nonnegativity or a solid simplex.
Catalogue: qt-def-the-simplex-n-m. -/
theorem scaledStdSimplex_one (n : ℕ) : scaledStdSimplex n 1 = stdSimplex ℝ (Fin (n + 1)) := by
  ext x; simp [scaledStdSimplex, stdSimplex]

/-- `Δ_n(0)` is the point `0`: catches a dropped nonnegativity or an unscaled simplex.
Catalogue: qt-def-the-simplex-n-m. -/
theorem scaledStdSimplex_zero (n : ℕ) : scaledStdSimplex n 0 = {0} := by
  ext x
  simp only [scaledStdSimplex, Set.mem_ofPred_eq, Nat.cast_zero, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h0, hs⟩
    rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => h0 i] at hs
    exact funext fun i => hs i (mem_univ i)
  · rintro rfl; simp

/-- The lattice points of `Δ_2(m)` are the triples `(a, b, c)`, `a + b + c = m`: catches a
wrong scaling.
Catalogue: qt-def-the-simplex-n-m. -/
theorem natCast_mem_scaledStdSimplex_iff (a : Fin 3 → ℕ) :
    (fun i => (a i : ℝ)) ∈ scaledStdSimplex 2 m ↔ a ∈ Finset.Nat.antidiagonalTuple 3 m := by
  rw [Finset.Nat.mem_antidiagonalTuple]
  simp only [scaledStdSimplex, Set.mem_ofPred_eq, Nat.cast_nonneg, implies_true, true_and]
  rw [← Nat.cast_sum, Nat.cast_inj]

/-- Test (`n = 2`): `Δ_2(2)` is cut into `2² = 4` triangles, as the 2-triangulation: catches
a dropped lower bound.
Catalogue: qt-con-the-hypersimplicial-decomposition-of-the-simplex-n-m. -/
theorem card_hypersimplexIndex_two_two : (hypersimplexIndex 2 2).card = 4 := by decide

/-- Test (`n = 2`): `Δ_2(3)` is cut into `3² = 9` triangles, as the 3-triangulation: catches a
dropped upper bound (the degenerate cell `k = 0`, a point).
Catalogue: qt-con-the-hypersimplicial-decomposition-of-the-simplex-n-m. -/
theorem card_hypersimplexIndex_two_three : (hypersimplexIndex 2 3).card = 9 := by decide

/-- `Δ_3(2)` is cut into four tetrahedra and one octahedron.
Catalogue: qt-con-the-hypersimplicial-decomposition-of-the-simplex-n-m. -/
theorem card_hypersimplexIndex_three_two : (hypersimplexIndex 3 2).card = 5 := by decide

/-- The barycentre of `Δ_2(2)` lies in the central (downward) triangle, floors `0`.
Catalogue: qt-con-the-hypersimplicial-decomposition-of-the-simplex-n-m. -/
theorem barycentre_mem_hypersimplicialDecomposition :
    (fun _ => 2 / 3 : Fin 3 → ℝ) ∈ hypersimplicialDecomposition 2 2 ⟨fun _ => 0, by decide⟩ := by
  refine ⟨⟨fun _ => by norm_num, ?_⟩, fun _ => ⟨by norm_num, by norm_num⟩⟩
  norm_num

/-- The corner triangle at `v₀` of `Δ_2(2)` (floors `(1, 0, 0)`) misses the opposite midpoint
`(0, 1, 1)`: catches a cell cut by the upper walls only.
Catalogue: qt-con-the-hypersimplicial-decomposition-of-the-simplex-n-m. -/
theorem not_mem_hypersimplicialDecomposition :
    (![0, 1, 1] : Fin 3 → ℝ) ∉ hypersimplicialDecomposition 2 2 ⟨![1, 0, 0], by decide⟩ := by
  rintro ⟨-, h⟩
  have := (h 0).1
  norm_num at this

/-- The faces opposite `v` containing the edge `E` are exactly the e-faces: catches e-faces
taken as the faces through one end of `E`.
Catalogue: qt-con-the-labelled-tetrahedron-3-m-e-with-e-faces-and-f-faces. -/
theorem isEFace_iff_subset (v : Fin 4) :
    FlipEdge.IsEFace v ↔ FlipEdge.tetrahedronEdge 1 .E ⊆ FlipEdge.tetrahedronFace 1 v := by
  refine ⟨fun hv x hx => ⟨hx.1, hx.2 v hv⟩, fun h hv => ?_⟩
  have hx : (Pi.single v 1 : Fin 4 → ℝ) ∈ FlipEdge.tetrahedronEdge 1 .E :=
    ⟨⟨fun w => by by_cases hw : w = v <;> simp [hw], by simp⟩,
      fun w hw => by rw [Pi.single_apply, if_neg (fun hwv : w = v => hw (hwv ▸ hv))]⟩
  simpa using (h hx).2

/-- The old and new diagonals `E` and `F` are opposite edges of the tetrahedron: catches `F`
labelled as a side.
Catalogue: qt-con-the-labelled-tetrahedron-3-m-e-with-e-faces-and-f-faces. -/
theorem labelledTetrahedronEdge_E_inter_F :
    FlipEdge.tetrahedronEdge 1 .E ∩ FlipEdge.tetrahedronEdge 1 .F = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun x ⟨⟨⟨_, hs⟩, hE⟩, ⟨_, hF⟩⟩ => ?_
  have h0 : ∀ w, x w = 0 := fun w => by
    fin_cases w
    exacts [hF 0 (by decide), hE 1 (by decide), hF 2 (by decide), hE 3 (by decide)]
  simp [h0] at hs

/-- Each face is an e-face or an f-face, not both: two of each.
Catalogue: qt-con-the-labelled-tetrahedron-3-m-e-with-e-faces-and-f-faces. -/
theorem isEFace_iff_not_isFFace (v : Fin 4) : FlipEdge.IsEFace v ↔ ¬ FlipEdge.IsFFace v := by
  unfold FlipEdge.IsEFace FlipEdge.IsFFace; revert v; decide

/-- Figures 10.1 and 10.4: `A` and `B` meet at an end of `E`, so the triangle of `T` with sides
`D`, `A`, `E` is an e-face, the face opposite `3`: catches the sides `A, B, C, D` rotated by one
vertex (an e-face with sides `A`, `B`, `E`).
Catalogue: qt-con-the-labelled-tetrahedron-3-m-e-with-e-faces-and-f-faces. -/
theorem exists_isEFace_A_D_subset :
    ∃ v, FlipEdge.IsEFace v ∧ FlipEdge.tetrahedronEdge 1 .A ⊆ FlipEdge.tetrahedronFace 1 v ∧
      FlipEdge.tetrahedronEdge 1 .D ⊆ FlipEdge.tetrahedronFace 1 v :=
  ⟨3, by unfold FlipEdge.IsEFace; decide, fun _ hx => ⟨hx.1, hx.2 3 (by decide)⟩,
    fun _ hx => ⟨hx.1, hx.2 3 (by decide)⟩⟩

/-- `Spec ℚ`. -/
abbrev specQ : Scheme := Spec (CommRingCat.of ℚ)

/-- Restriction data on `quad` with every scheme `Spec ℚ` (a point) and identity restrictions. -/
def idRes : quad.QuadRestriction where
  aSurface := specQ
  xSurface := specQ
  aQuad _ := specQ
  xQuad _ := specQ
  resA _ := 𝟙 _
  resX _ := 𝟙 _

end TriangulationSanity

namespace TriangulationSanity

namespace Prep

open unitInterval CombinatorialTriangulation Real Topology
open scoped Manifold

/-- The torus. -/
abbrev Torus : Type := Circle × Circle

/-- The once-punctured torus `S¹ × S¹ ∖ {(1, 1)}`. -/
def torusPunctured : PuncturedSurface ((𝓡 1).prod (𝓡 1)) Torus where
  punctures := {(1, 1)}
  meets_boundary x hx := by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact hx.elim
  finrank_eq := by simp [Module.finrank_prod]
  compactSpace := inferInstance
  t2Space := inferInstance

theorem torus_card_side (e : Fin 3) :
    Nat.card {p : Fin 2 × Fin 3 // p.2 = e} ∈ [1, 2] := by
  rw [Nat.card_eq_fintype_card]
  revert e
  decide

/-- The once-punctured torus: two faces, side `i` of each carrying the edge `i`. -/
abbrev torusΔ : CombinatorialTriangulation where
  Edge := Fin 3
  Face := Fin 2
  side _ i := i
  card_side := torus_card_side

/-- `s ↦ e^{2πis}`. -/
def ang (s : ℝ) : Circle := Circle.exp (2 * π * s)

theorem continuous_ang : Continuous ang := Circle.exp.continuous.comp (by fun_prop)

theorem ang_zero : ang 0 = 1 := by simp [ang]

theorem ang_one : ang 1 = 1 := by simp [ang]

theorem ang_eq_iff {s s' : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (hs' : s' ∈ Set.Icc (0 : ℝ) 1) :
    ang s = ang s' ↔ s = s' ∨ (s = 0 ∧ s' = 1) ∨ (s = 1 ∧ s' = 0) := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
    have e : s = s' + m := by nlinarith [pi_pos]
    have h1 : (m : ℝ) ≤ 1 := by linarith [hs.2, hs'.1]
    have h2 : -1 ≤ (m : ℝ) := by linarith [hs.1, hs'.2]
    have h1' : m ≤ 1 := by exact_mod_cast h1
    have h2' : -1 ≤ m := by exact_mod_cast h2
    interval_cases m
    · right; left; constructor <;> push_cast at e <;> linarith [hs.1, hs'.2]
    · left; simpa using e
    · right; right; constructor <;> push_cast at e <;> linarith [hs.2, hs'.1]
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · rw [ang_zero, ang_one]
    · rw [ang_zero, ang_one]

theorem ang_eq_one_iff {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : ang s = 1 ↔ s = 0 ∨ s = 1 := by
  rw [← ang_zero, ang_eq_iff hs ⟨le_rfl, zero_le_one⟩]
  constructor
  · rintro (h | ⟨-, h⟩ | ⟨h, -⟩)
    · exact Or.inl h
    · exact absurd h zero_ne_one
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨h, rfl⟩)

theorem exists_ang (a : Circle) : ∃ s ∈ Set.Ico (0 : ℝ) 1, ang s = a := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective a
  refine ⟨Int.fract (θ / (2 * π)), ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩,
    Circle.exp_eq_exp.2 ⟨-⌊θ / (2 * π)⌋, ?_⟩⟩
  rw [Int.fract]
  push_cast
  field_simp
  ring

/-- The point of the square hit by the point `x` of face `f`. -/
def sq (f : Fin 2) (x : stdSimplex ℝ (Fin 3)) : ℝ × ℝ :=
  if f = 0 then (x.1 1 + x.1 2, x.1 2) else (x.1 0, 1 - x.1 2)

theorem sq_zero (x : stdSimplex ℝ (Fin 3)) : sq 0 x = (x.1 1 + x.1 2, x.1 2) := rfl

theorem sq_one (x : stdSimplex ℝ (Fin 3)) : sq 1 x = (x.1 0, 1 - x.1 2) := rfl

theorem sum_three (x : stdSimplex ℝ (Fin 3)) : x.1 0 + x.1 1 + x.1 2 = 1 := by
  have := x.2.2
  rwa [Fin.sum_univ_three] at this

/-- The gluing of the two faces onto the torus, vertices included. -/
def torusMap : C(Σ _ : Fin 2, stdSimplex ℝ (Fin 3), Torus) where
  toFun p := (ang (sq p.1 p.2).1, ang (sq p.1 p.2).2)
  continuous_toFun := by
    refine continuous_sigma fun f => ?_
    have hc : ∀ j, Continuous fun x : stdSimplex ℝ (Fin 3) => x.1 j :=
      fun j => (continuous_apply j).comp continuous_subtype_val
    fin_cases f
    · exact (continuous_ang.comp ((hc 1).add (hc 2))).prodMk (continuous_ang.comp (hc 2))
    · exact (continuous_ang.comp (hc 0)).prodMk
        (continuous_ang.comp (continuous_const.sub (hc 2)))

theorem torusMap_apply (f : Fin 2) (x : stdSimplex ℝ (Fin 3)) :
    torusMap ⟨f, x⟩ = (ang (sq f x).1, ang (sq f x).2) := rfl

/-- A vertex of a face is sent to the puncture. -/
theorem torusMap_vertex (f : Fin 2) (x : stdSimplex ℝ (Fin 3)) {j : Fin 3} (hj : x.1 j = 1) :
    torusMap ⟨f, x⟩ = (1, 1) := by
  have h0 := x.2.1 0
  have h1 := x.2.1 1
  have h2 := x.2.1 2
  have hs := sum_three x
  rw [torusMap_apply]
  fin_cases f <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hj ⊢ <;>
    simp only [sq_zero, sq_one] <;>
    first
    | (rw [show x.1 1 + x.1 2 = 0 by linarith, show x.1 2 = 0 by linarith, ang_zero])
    | (rw [show x.1 1 + x.1 2 = 1 by linarith, show x.1 2 = 0 by linarith, ang_zero, ang_one])
    | (rw [show x.1 1 + x.1 2 = 1 by linarith, hj, ang_one])
    | (rw [hj, show (1 : ℝ) - x.1 2 = 1 by linarith, ang_one])
    | (rw [show x.1 0 = 0 by linarith, show (1 : ℝ) - x.1 2 = 1 by linarith, ang_zero, ang_one])
    | (rw [show x.1 0 = 0 by linarith, hj, sub_self, ang_zero])

/-- Only the vertices of the faces are sent to the puncture. -/
theorem torusMap_ne (f : Fin 2) (x : stdSimplex ℝ (Fin 3)) (hx : ∀ j, x.1 j ≠ 1) :
    torusMap ⟨f, x⟩ ≠ (1, 1) := by
  have h0 := x.2.1 0
  have h1 := x.2.1 1
  have h2 := x.2.1 2
  have hs := sum_three x
  rw [torusMap_apply]
  intro h
  obtain ⟨ha, hb⟩ := Prod.mk.inj h
  fin_cases f
  · simp only [Fin.zero_eta, sq_zero] at ha hb
    rw [ang_eq_one_iff ⟨by linarith, by linarith⟩] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact hx 0 (by linarith)
    · exact hx 2 hb
    · exact hx 1 (by linarith)
    · exact hx 2 hb
  · simp only [Fin.mk_one, sq_one] at ha hb
    rw [ang_eq_one_iff ⟨by linarith, by linarith⟩] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact hx 2 (by linarith)
    · exact hx 1 (by linarith)
    · exact hx 0 ha
    · exact hx 0 ha

theorem ang_eq_of {s s' : ℝ} (h : s = s' ∨ (s = 0 ∧ s' = 1) ∨ (s = 1 ∧ s' = 0)) :
    ang s = ang s' := by
  rcases h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · rw [ang_zero, ang_one]
  · rw [ang_zero, ang_one]

/-- The point `(a, b, c)` of the triangle. -/
def mk3 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a + b + c = 1) :
    stdSimplex ℝ (Fin 3) :=
  ⟨![a, b, c], fun j => by fin_cases j <;> simpa, by simpa [Fin.sum_univ_three] using h⟩

theorem ext3 {x y : stdSimplex ℝ (Fin 3)} (h0 : x.1 0 = y.1 0) (h1 : x.1 1 = y.1 1)
    (h2 : x.1 2 = y.1 2) : x = y :=
  Subtype.ext (funext fun j => by fin_cases j <;> assumption)

theorem mem_carrier {z : Torus} : z ∈ torusPunctured.carrier ↔ z ≠ (1, 1) := by
  simp [PuncturedSurface.carrier, torusPunctured]

/-- The faces minus their vertices inside the faces. -/
def incl : torusΔ.CutSurface → Σ _ : Fin 2, stdSimplex ℝ (Fin 3) :=
  Sigma.map id fun _ => Subtype.val

theorem isInducing_incl : IsInducing incl :=
  (isInducing_sigmaMap Function.injective_id).2 fun _ => IsInducing.subtypeVal

theorem mem_range_incl {k : Σ _ : Fin 2, stdSimplex ℝ (Fin 3)} (hk : torusMap k ≠ (1, 1)) :
    k ∈ Set.range incl :=
  ⟨⟨k.1, k.2, fun _ hj => hk (torusMap_vertex k.1 k.2 hj)⟩, rfl⟩

/-- The gluing map of the two ideal triangles onto the once-punctured torus. -/
def realMap : C(torusΔ.CutSurface, torusPunctured.carrier) where
  toFun p := ⟨torusMap (incl p), mem_carrier.2 (torusMap_ne p.1 p.2.1 p.2.2)⟩
  continuous_toFun := (torusMap.continuous.comp
    (continuous_sigma_map.2 fun _ => continuous_subtype_val)).subtype_mk _

theorem isClosedMap_realMap : IsClosedMap realMap := by
  intro C hC
  have hCK : C = incl ⁻¹' closure (incl '' C) := by
    rw [← isInducing_incl.closure_eq_preimage_closure_image, hC.closure_eq]
  have e : realMap '' C = Subtype.val ⁻¹' (torusMap '' closure (incl '' C)) := by
    ext z
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact ⟨incl c, (Set.ext_iff.1 hCK c).1 hc, rfl⟩
    · rintro ⟨k, hk, hkz⟩
      obtain ⟨c, rfl⟩ := mem_range_incl (hkz ▸ mem_carrier.1 z.2)
      exact ⟨c, (Set.ext_iff.1 hCK c).2 hk, Subtype.ext hkz⟩
  rw [e]
  exact (isClosed_closure.isCompact.image torusMap.continuous).isClosed.preimage
    continuous_subtype_val

theorem realMap_surjective : Function.Surjective realMap := by
  rintro ⟨⟨a, b⟩, hz⟩
  rw [mem_carrier] at hz
  obtain ⟨s, hs, rfl⟩ := exists_ang a
  obtain ⟨t, ht, rfl⟩ := exists_ang b
  have hst : ¬ (s = 0 ∧ t = 0) := by
    rintro ⟨rfl, rfl⟩
    exact hz (by rw [ang_zero])
  rcases le_or_gt t s with h | h
  · refine ⟨⟨0, mk3 (1 - s) (s - t) t (by linarith [hs.2]) (by linarith) ht.1 (by ring), ?_⟩,
      ?_⟩
    · intro j
      fin_cases j <;> simp [mk3] <;> intro hj
      · exact hst ⟨by linarith, by linarith [ht.1]⟩
      · linarith [hs.2, ht.1]
      · linarith [ht.2]
    · refine Subtype.ext ?_
      change torusMap ⟨0, _⟩ = _
      rw [torusMap_apply, sq_zero]
      simp [mk3]
  · refine ⟨⟨1, mk3 s (t - s) (1 - t) hs.1 (by linarith) (by linarith [ht.2]) (by ring), ?_⟩,
      ?_⟩
    · intro j
      fin_cases j <;> simp [mk3] <;> intro hj
      · linarith [hs.2]
      · linarith [ht.2, hs.1]
      · linarith [hs.1]
    · refine Subtype.ext ?_
      change torusMap ⟨1, _⟩ = _
      rw [torusMap_apply, sq_one]
      simp [mk3]

theorem eq_of_torusMap_eq {f : Fin 2} {x y : stdSimplex ℝ (Fin 3)} (hx : ∀ j, x.1 j ≠ 1)
    (hy : ∀ j, y.1 j ≠ 1) (h : torusMap ⟨f, x⟩ = torusMap ⟨f, y⟩) : x = y := by
  have := x.2.1 0; have := x.2.1 1; have := x.2.1 2; have := sum_three x
  have := y.2.1 0; have := y.2.1 1; have := y.2.1 2; have := sum_three y
  rw [torusMap_apply, torusMap_apply] at h
  obtain ⟨ha, hb⟩ := Prod.mk.inj h
  fin_cases f
  · simp only [Fin.zero_eta, sq_zero] at ha hb
    rw [ang_eq_iff ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩] at ha hb
    rcases ha with ha | ⟨ha, -⟩ | ⟨-, ha⟩
    · rcases hb with hb | ⟨-, hb⟩ | ⟨hb, -⟩
      · exact ext3 (by linarith) (by linarith) hb
      · exact absurd hb (hy 2)
      · exact absurd hb (hx 2)
    · exact absurd (by linarith) (hx 0)
    · exact absurd (by linarith) (hy 0)
  · simp only [Fin.mk_one, sq_one] at ha hb
    rw [ang_eq_iff ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩] at ha hb
    rcases ha with ha | ⟨-, ha⟩ | ⟨ha, -⟩
    · rcases hb with hb | ⟨hb, -⟩ | ⟨-, hb⟩
      · exact ext3 ha (by linarith) (by linarith)
      · exact absurd (by linarith) (hx 2)
      · exact absurd (by linarith) (hy 2)
    · exact absurd ha (hy 0)
    · exact absurd ha (hx 0)

theorem glue_of_torusMap_eq {x y : stdSimplex ℝ (Fin 3)} (hx : ∀ j, x.1 j ≠ 1)
    (h : torusMap ⟨0, x⟩ = torusMap ⟨1, y⟩) :
    ∃ i t, x = triangleEdge i t ∧ y = triangleEdge i (σ t) := by
  have := x.2.1 0; have := x.2.1 1; have := x.2.1 2; have := sum_three x
  have := y.2.1 0; have := y.2.1 1; have := y.2.1 2; have := sum_three y
  rw [torusMap_apply, torusMap_apply, sq_zero, sq_one] at h
  obtain ⟨ha, hb⟩ := Prod.mk.inj h
  rw [ang_eq_iff ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩] at ha hb
  rcases ha with ha | ⟨ha, -⟩ | ⟨ha, ha'⟩
  · rcases hb with hb | ⟨hb, hb'⟩ | ⟨hb, -⟩
    · refine ⟨2, ⟨x.1 0, by linarith, by linarith⟩, ?_, ?_⟩ <;>
        refine ext3 ?_ ?_ ?_ <;> simp [triangleEdge] <;> linarith
    · refine ⟨0, ⟨x.1 1, by linarith, by linarith⟩, ?_, ?_⟩ <;>
        refine ext3 ?_ ?_ ?_ <;> simp [triangleEdge] <;> linarith
    · exact absurd hb (hx 2)
  · exact absurd (by linarith) (hx 0)
  · rcases hb with hb | ⟨hb, -⟩ | ⟨hb, -⟩
    · refine ⟨1, ⟨x.1 2, by linarith, by linarith⟩, ?_, ?_⟩ <;>
        refine ext3 ?_ ?_ ?_ <;> simp [triangleEdge] <;> linarith
    · exact absurd (by linarith) (hx 1)
    · exact absurd hb (hx 2)

/-- Glued sides have one image on the torus. -/
theorem torusMap_triangleEdge (i : Fin 3) (t : I) :
    torusMap ⟨0, triangleEdge i t⟩ = torusMap ⟨1, triangleEdge i (σ t)⟩ := by
  rw [torusMap_apply, torusMap_apply, sq_zero, sq_one, Prod.mk.injEq]
  refine ⟨ang_eq_of ?_, ang_eq_of ?_⟩ <;> fin_cases i <;> simp [triangleEdge]

/-- The once-punctured torus is glued from two ideal triangles along three edges. -/
def torusRealization : torusΔ.IdealRealization torusPunctured.carrier where
  toFun := realMap
  isQuotientMap := isClosedMap_realMap.isQuotientMap realMap.continuous realMap_surjective
  apply_eq_iff p q := by
    constructor
    · intro h
      have h' : torusMap (incl p) = torusMap (incl q) := congrArg Subtype.val h
      obtain ⟨f, x, hx⟩ := p
      obtain ⟨g, y, hy⟩ := q
      change torusMap ⟨f, x⟩ = torusMap ⟨g, y⟩ at h'
      fin_cases f <;> fin_cases g
      · obtain rfl := eq_of_torusMap_eq hx hy h'
        exact .refl _
      · obtain ⟨i, t, hxi, hyi⟩ := glue_of_torusMap_eq hx h'
        exact .rel _ _ ⟨0, 1, i, i, t, fun e => zero_ne_one (congrArg Prod.fst e), rfl,
          rfl, hxi, rfl, hyi⟩
      · obtain ⟨i, t, hyi, hxi⟩ := glue_of_torusMap_eq hy h'.symm
        exact .symm _ _ (.rel _ _ ⟨0, 1, i, i, t, fun e => zero_ne_one (congrArg Prod.fst e),
          rfl, rfl, hyi, rfl, hxi⟩)
      · obtain rfl := eq_of_torusMap_eq hx hy h'
        exact .refl _
    · intro h
      induction h with
      | rel a b hab =>
        obtain ⟨f, g, i, j, t, hne, hs, ha, hta, hb, htb⟩ := hab
        change i = j at hs
        subst hs
        obtain ⟨f', a⟩ := a
        obtain ⟨g', b⟩ := b
        obtain rfl : f' = f := ha
        obtain rfl : g' = g := hb
        refine Subtype.ext ?_
        change torusMap ⟨f', a.1⟩ = torusMap ⟨g', b.1⟩
        rw [hta, htb]
        fin_cases f' <;> fin_cases g'
        · exact absurd rfl hne
        · exact torusMap_triangleEdge i t
        · rw [← symm_symm t, symm_symm (σ t)]
          exact (torusMap_triangleEdge i (σ t)).symm
        · exact absurd rfl hne
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The ideal triangulation of the once-punctured torus by two triangles and three edges. -/
def torusIdealTriangulation : torusPunctured.IdealTriangulation := ⟨torusΔ, torusRealization⟩

/-- The Coxeter system of type `A₂`: the Weyl group `S₃` of `SL₃`. -/
def csA2 : CoxeterSystem (CoxeterMatrix.A 2) (CoxeterMatrix.A 2).Group :=
  (CoxeterMatrix.A 2).toCoxeterSystem

/-- The braid relation `s₁ s₀ s₁ = s₀ s₁ s₀` of `A₂`. -/
theorem braid_A2 : csA2.simple 1 * csA2.simple 0 * csA2.simple 1 =
    csA2.simple 0 * csA2.simple 1 * csA2.simple 0 := by
  have h := csA2.simple_mul_simple_pow 0 1
  have hM : (CoxeterMatrix.A 2) 0 1 = 3 := by decide
  rw [hM] at h
  have h' : (csA2.simple 0 * csA2.simple 1 * csA2.simple 0) *
      (csA2.simple 1 * csA2.simple 0 * csA2.simple 1) = 1 := by
    simpa [pow_succ, mul_assoc] using h
  rw [eq_inv_of_mul_eq_one_left h']
  simp [mul_assoc]

/-- The six elements of `S₃`, as words in `s₀, s₁`. -/
def elemsA2 : Set (CoxeterMatrix.A 2).Group :=
  {1, csA2.simple 0, csA2.simple 1, csA2.simple 0 * csA2.simple 1,
    csA2.simple 1 * csA2.simple 0, csA2.simple 0 * csA2.simple 1 * csA2.simple 0}

theorem simple_mul_mem_elemsA2 (i : Fin 2) {w} (hw : w ∈ elemsA2) :
    csA2.simple i * w ∈ elemsA2 := by
  have hb := braid_A2
  simp only [elemsA2, Set.mem_insert_iff, Set.mem_singleton_iff] at hw ⊢
  fin_cases i <;> rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [← mul_assoc, hb]

theorem mem_elemsA2 (w : (CoxeterMatrix.A 2).Group) : w ∈ elemsA2 := by
  obtain ⟨ω, rfl⟩ := csA2.wordProd_surjective w
  induction ω with
  | nil => simp [elemsA2]
  | cons i ω ih => rw [CoxeterSystem.wordProd_cons]; exact simple_mul_mem_elemsA2 i ih

/-- Every element of `S₃` has length at most `3`. -/
theorem length_le_three (w : (CoxeterMatrix.A 2).Group) : csA2.length w ≤ 3 := by
  have hw := mem_elemsA2 w
  have h2 := csA2.length_wordProd_le [0, 1]
  have h2' := csA2.length_wordProd_le [1, 0]
  have h3 := csA2.length_wordProd_le [0, 1, 0]
  simp only [CoxeterSystem.wordProd_cons, CoxeterSystem.wordProd_nil, mul_one,
    List.length_cons, List.length_nil] at h2 h2' h3
  simp only [elemsA2, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [mul_assoc] <;> omega

/-- The transpositions `(0 1)`, `(1 2)` satisfy the Coxeter relations of `A₂`. -/
theorem isLiftable_swapsA2 :
    (CoxeterMatrix.A 2).IsLiftable
      (![Equiv.swap 0 1, Equiv.swap 1 2] : Fin 2 → Equiv.Perm (Fin 3)) := by
  intro i i'; fin_cases i <;> fin_cases i' <;> decide

/-- `S₃` as permutations of `Fin 3`: `s₀ ↦ (0 1)`, `s₁ ↦ (1 2)`. -/
def toPermA2 : (CoxeterMatrix.A 2).Group →* Equiv.Perm (Fin 3) :=
  csA2.lift ⟨![Equiv.swap 0 1, Equiv.swap 1 2], isLiftable_swapsA2⟩

/-- `s₀ s₁ s₀` is a reduced word (of the longest element `w₀` of `S₃`). -/
theorem isReduced_010 : csA2.IsReduced [0, 1, 0] := by
  have hle := csA2.length_wordProd_le [0, 1, 0]
  have hpar : csA2.length (csA2.wordProd [0, 1, 0]) % 2 = 1 := by
    simp only [CoxeterSystem.wordProd_cons, CoxeterSystem.wordProd_nil, mul_one]
    rw [csA2.length_mul_mod_two, Nat.add_mod, csA2.length_mul_mod_two]
    simp
  have hne : csA2.length (csA2.wordProd [0, 1, 0]) ≠ 1 := by
    intro h
    obtain ⟨i, hi⟩ := (CoxeterSystem.length_eq_one_iff (cs := csA2)).1 h
    have := congrArg toPermA2 hi
    simp only [CoxeterSystem.wordProd_cons, CoxeterSystem.wordProd_nil, mul_one, map_mul,
      toPermA2] at this
    fin_cases i <;> revert this <;> decide
  simp only [List.length_cons, List.length_nil] at hle
  change csA2.length _ = 3
  omega

/-- The split torus `Spec ℚ[ℤ^ι]`, with a coordinate for each `i : ι`. -/
abbrev coordTorus (ι : Type) : Scheme := Spec (CommRingCat.of (AddMonoidAlgebra ℚ (ι →₀ ℤ)))

/-- The monomial map `coordTorus ι ⟶ coordTorus κ` pulling the coordinate `k` back to `φ k`. -/
def monomialMap {ι κ : Type} (φ : κ → ι) : coordTorus ι ⟶ coordTorus κ :=
  Spec.map (CommRingCat.ofHom
    (AddMonoidAlgebra.mapDomainRingHom ℚ (Finsupp.mapDomain.addMonoidHom φ)))

/-- A monomial map with injective index map is dominant: its ring map is injective. -/
theorem isDominant_monomialMap {ι κ : Type} {φ : κ → ι} (hφ : Function.Injective φ) :
    IsDominant (monomialMap φ) := by
  refine ⟨?_⟩
  change DenseRange (PrimeSpectrum.comap _)
  rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical]
  intro x hx
  have hinj : Function.Injective
      (AddMonoidAlgebra.mapDomainRingHom ℚ (Finsupp.mapDomain.addMonoidHom φ)) :=
    AddMonoidAlgebra.mapDomain_injective (Finsupp.mapDomain_injective (M := ℤ) hφ)
  have hx0 : x = 0 := hinj (by simpa [RingHom.mem_ker] using hx)
  rw [hx0]
  exact zero_mem _

theorem eye_card_side (e : Fin 4 ⊕ Fin 4) :
    Nat.card {p : Fin 4 × Fin 3 //
      (![.inl p.1, .inr p.1, .inl (p.1 + 1)] : Fin 3 → Fin 4 ⊕ Fin 4) p.2 = e} ∈ [1, 2] := by
  rw [Nat.card_eq_fintype_card]
  revert e
  decide

/-- The once-punctured square, the 2:1 cover of the eye ramified at its puncture: face `k` is
`(ṽ, pₖ, pₖ₊₁)`, with sides the spoke `inl k`, the boundary side `inr k`, the spoke `inl (k+1)`
(FG Figure 10.8, left picture). -/
abbrev eyeCover : CombinatorialTriangulation where
  Edge := Fin 4 ⊕ Fin 4
  Face := Fin 4
  side k := ![.inl k, .inr k, .inl (k + 1)]
  card_side := eye_card_side

/-- The spokes are the internal edges, the sides of the square are not. -/
theorem eyeCover_isInteriorEdge_iff (e : Fin 4 ⊕ Fin 4) :
    eyeCover.IsInteriorEdge e ↔ e.isLeft := by
  rw [CombinatorialTriangulation.IsInteriorEdge, Nat.card_eq_fintype_card]
  revert e
  decide

/-- The edges of the sub-polygon made of the faces meeting `e`: the quadrilateral `Q_e` (four
sides and the diagonal `e`) for a spoke, the face `k` for the side `inr k`. -/
def eyeNbhd (e : Fin 4 ⊕ Fin 4) : Finset (Fin 4 ⊕ Fin 4) :=
  (Finset.univ.filter fun p : Fin 4 × Fin 3 => eyeCover.side p.1 p.2 = e).biUnion
    fun p => Finset.univ.image (eyeCover.side p.1)

end Prep

/-- FG's datum `𝐓` (Definition 8.3) for `G = SL₃` on the once-punctured torus: the two-triangle
ideal triangulation, the vertex `0` of each face, and the reduced word `s₀ s₁ s₀` of the longest
element `w₀` of `W = S₃` (type `A₂`).
Catalogue: qt-def-the-combinatorial-data-t-triangulation-vertex-choices-reduce. -/
def torusDatumA2_prepWitness : Prep.torusPunctured.TriangulationDatum Prep.csA2 where
  triangulation := Prep.torusIdealTriangulation
  vertex _ := 0
  word := [0, 1, 0]
  isReduced := Prep.isReduced_010
  length_le w := Prep.length_le_three w

/-- Stand-in restriction data for `G = SL₂ / PGL₂` on the 2:1 cover of the eye (Figure 10.8, left
picture): `A_{SL₂,Ŝ}` the coordinate torus on the eight edges, `X_{PGL₂,Ŝ}` the one on the four
spokes; `A_{SL₂,Q_E}` the torus on the edges of `Q_E`, `X_{PGL₂,Q_E}` the one on its diagonal
`E`; the restrictions read off those coordinates (monomial maps).
Catalogue: qt-def-generic-edge-of-a-triangulation. -/
def eyeCoverRestriction_prepWitness : Prep.eyeCover.QuadRestriction where
  aSurface := Prep.coordTorus (Fin 4 ⊕ Fin 4)
  xSurface := Prep.coordTorus (Fin 4)
  aQuad e := Prep.coordTorus (Prep.eyeNbhd e)
  xQuad e := Prep.coordTorus {s : Fin 4 // Sum.inl s = e}
  resA _ := Prep.monomialMap Subtype.val
  resX _ := Prep.monomialMap Subtype.val

/-- Hitting the generic point of an irreducible target makes a morphism dominant. -/
theorem isDominant_of_genericPoint_mem_range {X Y : Scheme} [QuasiSober Y] [IrreducibleSpace Y]
    (f : X ⟶ Y) (h : genericPoint Y ∈ Set.range f) : IsDominant f := by
  refine ⟨dense_iff_closure_eq.2 (Set.eq_univ_of_univ_subset ?_)⟩
  rw [← genericPoint_closure]
  exact closure_mono (Set.singleton_subset_iff.2 h)

/-- One vertex, the half-edges `(·, 0)` and `(·, 1)` joined by a loop, `(·, 2)` a leg: dual to a
self-folded triangle. -/
def loopTripod : TrivalentRibbonGraph where
  Vertex := Unit
  pair p := (p.1, ![1, 0, 2] p.2)
  pair_involutive := fun ⟨_, i⟩ => by fin_cases i <;> rfl

/-- At the edge `m = 0` there is no cell: catches a cell index not bounded by `m`.
Catalogue: qt-con-the-hypersimplicial-decomposition-of-the-simplex-n-m. -/
theorem hypersimplexIndex_zero (n : ℕ) : hypersimplexIndex n 0 = ∅ := by
  ext k; exact (k 0).elim0

/-- At `m = 0` the cells do not cover `Δ_n(0) = {0}`: Lemma 10.2 needs `0 < m`.
Catalogue: qt-con-the-hypersimplicial-decomposition-of-the-simplex-n-m. -/
theorem iUnion_hypersimplicialDecomposition_zero_ne (n : ℕ) :
    ⋃ k, hypersimplicialDecomposition n 0 k ≠ scaledStdSimplex n 0 := by
  intro h
  have h0 : (0 : Fin (n + 1) → ℝ) ∈ scaledStdSimplex n 0 := ⟨fun _ => le_rfl, by simp⟩
  rw [← h, Set.mem_iUnion] at h0
  obtain ⟨k, -⟩ := h0
  exact (k.1 0).elim0

/-- Lemma 10.2 inside the printed domain, `n = 2`, `m = 1`: the one cell is the whole triangle.
Catalogue: qt-con-the-hypersimplicial-decomposition-of-the-simplex-n-m. -/
theorem iUnion_hypersimplicialDecomposition_two_one :
    ⋃ k, hypersimplicialDecomposition 2 1 k = scaledStdSimplex 2 1 := by
  refine Set.Subset.antisymm (Set.iUnion_subset fun _ _ hx => hx.1) fun x hx => ?_
  refine Set.mem_iUnion.2 ⟨⟨0, by decide⟩, hx, fun i => ⟨by simpa using hx.1 i, ?_⟩⟩
  have := Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)
  rw [hx.2] at this
  simpa using this

end TriangulationSanity
