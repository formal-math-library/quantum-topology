/-
Tests for smooth ideal triangulations of oriented surfaces.
-/
import Canon.Surface.IdealTriangulation.Smooth
import Canon.Lemmas.Surface.IdealRealization.EulerCharacteristic
import Canon.Lemmas.Surface.IdealRealization.SmoothTriangulation
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Tests for `Surface.IdealTriangulation.IsSmooth`

* Examples: for every finite gluing pattern in which no edge is a side three times, the glued
  space of ideal triangles, with the atlas and the orientation of
  `Canon/Lemmas/Surface/IdealRealization`, is smoothly triangulated by its own triangles.  This
  covers the triangle, the square cut by a diagonal, the once-punctured torus and the
  thrice-punctured sphere, whose patterns are written out.
* Non-examples: the same triangulations are not smooth for the reversed orientation.  The
  triangle has a triangulation with the same edges as its smooth one, with a face map which is
  smooth in the open triangle and not differentiable at a side: it is not smooth for any
  orientation.  Nor is the triangulation by the inverse face map, which is smooth up to the
  sides and not immersed along one of them.
* Properties: the orientation is determined by a smooth triangulation, the reversed orientation
  is never compatible, the surface has dimension two, and the sides of the faces are smooth
  arcs.  The Euler characteristic is the number of edges minus twice the number of faces, so
  that with `d` boundary edges there are `-3 χ(S) + 2 d` edges and `-2 χ(S) + d` faces.
-/

namespace Surface

namespace IdealTriangulationSmoothSanity

open scoped Manifold ContDiff Topology
open Module IdealTriangulation

section General

variable {F E : Type*} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E' H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- Every point of the ideal triangle is the image of a point of the plane under the affine
parametrisation. -/
theorem exists_planeToTriangle_eq (y : idealTriangle) :
    ∃ p : EuclideanSpace ℝ (Fin 2), planeToTriangle p = y := by
  refine ⟨!₂[(y : Fin 3 → ℝ) 1, (y : Fin 3 → ℝ) 2], ?_⟩
  have hs := idealTriangle_sum_three y.2
  funext i
  fin_cases i
  · change 1 - (y : Fin 3 → ℝ) 1 - (y : Fin 3 → ℝ) 2 = (y : Fin 3 → ℝ) 0
    linarith
  · rfl
  · rfl

/-- Two orientations which agree with bases having the same vectors, at the same point, have the
same value there. -/
theorem toFun_eq_of_basis {o o' : Manifold.Orientation I S} {x : S} (u u' : S) (hu : u = x)
    (hu' : u' = x) (hd : finrank ℝ E' = 2) (b : Basis (Fin 2) ℝ (TangentSpace I u))
    (b' : Basis (Fin 2) ℝ (TangentSpace I u')) (hb : ∀ i, (b i : E') = (b' i : E'))
    (h1 : (b.reindex (finCongr hd.symm)).orientation = o.toFun u)
    (h2 : (b'.reindex (finCongr hd.symm)).orientation = o'.toFun u') :
    o.toFun x = o'.toFun x := by
  subst hu
  subst hu'
  have hbb : b = b' := Basis.eq_of_apply_eq hb
  rw [← h1, ← h2, hbb]

/-- A smooth ideal triangulation determines the orientation of the surface: it is compatible
with one orientation at most. -/
theorem eq_of_isSmooth {o o' : Manifold.Orientation I S} {T : IdealTriangulation S F E}
    (h : T.IsSmooth I o) (h' : T.IsSmooth I o') : o = o' := by
  obtain ⟨hd, hg⟩ := h
  obtain ⟨_, hg'⟩ := h'
  have key : ∀ x, o.toFun x = o'.toFun x := by
    intro x
    obtain ⟨f, y, rfl⟩ := T.exists_faceMap_eq x
    obtain ⟨p, hp⟩ := exists_planeToTriangle_eq y
    have hpm : planeToTriangle p ∈ idealTriangle := hp ▸ y.2
    have hy : (⟨planeToTriangle p, hpm⟩ : idealTriangle) = y := Subtype.ext hp
    obtain ⟨g, hgf, -, hgb⟩ := hg f
    obtain ⟨g', hgf', -, hgb'⟩ := hg' f
    obtain ⟨b, hb1, hb2⟩ := hgb p hpm
    obtain ⟨b', hb1', hb2'⟩ := hgb' p hpm
    have hgg : g p = g' p := by rw [hgf p hpm, hgf' p hpm]
    refine toFun_eq_of_basis (g p) (g' p) (by rw [hgf p hpm, hy]) (by rw [hgf' p hpm, hy]) hd b b'
      (fun i => ?_) hb2 hb2'
    have hm : mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I g
        (planeToTriangle ⁻¹' idealTriangle) p
        = mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I g'
          (planeToTriangle ⁻¹' idealTriangle) p :=
      mfderivWithin_congr (fun q hq => by rw [hgf q hq, hgf' q hq]) hgg
    rw [hb1 i, hb1' i]
    exact DFunLike.congr_fun hm _
  cases o
  cases o'
  congr
  funext x
  exact key x

/-- An orientation of a surface with a point differs from its reverse. -/
theorem neg_ne_self [Nonempty S] (o : Manifold.Orientation I S) : -o ≠ o := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty S›
  have hx : (-o).toFun x = o.toFun x := by rw [h]
  exact Module.Ray.ne_neg_self (o.toFun x) hx.symm

/-- A triangulation with at least one face, smooth for an orientation, is not smooth for the
reversed orientation: the sides of its faces follow each other counterclockwise, not
clockwise. -/
theorem not_isSmooth_neg [Nonempty F] {o : Manifold.Orientation I S}
    {T : IdealTriangulation S F E} (h : T.IsSmooth I o) : ¬ T.IsSmooth I (-o) := by
  intro h'
  obtain ⟨f⟩ := ‹Nonempty F›
  have : Nonempty S := ⟨T.faceMap f ⟨![1 / 3, 1 / 3, 1 / 3], by
    refine ⟨⟨fun i => ?_, ?_⟩, fun i => ?_⟩
    · fin_cases i <;> norm_num
    · simp [Fin.sum_univ_three]; norm_num
    · fin_cases i <;> norm_num⟩⟩
  exact neg_ne_self o (eq_of_isSmooth h' h)

/-- A surface with a smooth ideal triangulation has dimension two. -/
theorem finrank_eq_two_of_isSmooth {o : Manifold.Orientation I S} {T : IdealTriangulation S F E}
    (h : T.IsSmooth I o) : finrank ℝ E' = 2 :=
  h.1

/-- The sides of the faces of a smooth ideal triangulation are smooth arcs: the side `k` of a
face, parametrised by the barycentric coordinate at the vertex `k + 1`, is the restriction to the
open unit interval of a map which is smooth there. -/
theorem exists_contMDiffOn_side_of_isSmooth {o : Manifold.Orientation I S}
    {T : IdealTriangulation S F E} (h : T.IsSmooth I o) (f : F) (k : Fin 3) :
    ∃ γ : ℝ → S, ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Set.Ioo 0 1) ∧
      ∀ x : idealTriangle, (x : Fin 3 → ℝ) (k + 2) = 0 →
        γ ((x : Fin 3 → ℝ) (k + 1)) = T.faceMap f x := by
  obtain ⟨hd, hg⟩ := h
  obtain ⟨g, hgf, hgs, -⟩ := hg f
  let c : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => !₂[sideAt k t 1, sideAt k t 2]
  have hc : ∀ t, planeToTriangle (c t) = sideAt k t := by
    intro t
    have hsum : sideAt k t 0 + sideAt k t 1 + sideAt k t 2 = 1 := by
      fin_cases k <;> simp [sideAt]
    funext i
    fin_cases i
    · change 1 - sideAt k t 1 - sideAt k t 2 = sideAt k t 0
      linarith
    · rfl
    · rfl
  have hcs : ContDiff ℝ ∞ c := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i <;> fin_cases k <;> simp [c, sideAt] <;> fun_prop
  refine ⟨fun t => g (c t), hgs.comp hcs.contMDiff.contMDiffOn fun t ht => ?_, fun x hx => ?_⟩
  · change planeToTriangle (c t) ∈ idealTriangle
    rw [hc]
    exact sideAt_mem k ht.1 ht.2
  · have e : planeToTriangle (c ((x : Fin 3 → ℝ) (k + 1))) = x :=
      (hc _).trans (eq_sideAt x.2 hx).symm
    have hm : planeToTriangle (c ((x : Fin 3 → ℝ) (k + 1))) ∈ idealTriangle := by
      rw [e]
      exact x.2
    change g (c ((x : Fin 3 → ℝ) (k + 1))) = T.faceMap f x
    rw [hgf _ hm]
    congr 1
    exact Subtype.ext e

/-- The Euler characteristic of a smoothly triangulated surface is the number of edges minus twice
the number of faces. -/
theorem eulerCharacteristic_eq_of_isSmooth {o : Manifold.Orientation I S}
    {T : IdealTriangulation S F E} :
    T.IsSmooth I o →
      AlgebraicTopology.eulerCharacteristic S = (Nat.card E : ℤ) - 2 * Nat.card F :=
  fun _ => T.eulerCharacteristic_eq

/-- The numbers of edges and of faces of a smooth ideal triangulation of an oriented surface `S`
with `d` boundary edges are `-3 χ(S) + 2 d` and `-2 χ(S) + d`, where `χ(S)` is the Euler
characteristic of `S`. -/
theorem card_eq_of_isSmooth {o : Manifold.Orientation I S} {T : IdealTriangulation S F E} :
    T.IsSmooth I o →
      (Nat.card E : ℤ) = -3 * AlgebraicTopology.eulerCharacteristic S
          + 2 * Nat.card {e : E // T.IsBoundaryEdge e} ∧
        (Nat.card F : ℤ) = -2 * AlgebraicTopology.eulerCharacteristic S
          + Nat.card {e : E // T.IsBoundaryEdge e} :=
  fun _ => ⟨T.card_edges_eq, T.card_faces_eq⟩

end General

section Glued

variable {F E : Type*} {side : F → Fin 3 → E}

/-- The glued space of a finite gluing pattern, with its charts and its orientation, is
triangulated smoothly by its own triangles, and their sides follow each other
counterclockwise. -/
theorem ofSide_isSmooth [Finite F] [hs : Fact (SideLeTwo side)]
    (hsurj : ∀ e : E, ∃ f k, side f k = e) :
    (IdealTriangulation.ofSide side hsurj hs.out).IsSmooth (𝓡∂ 2)
      (IdealRealization.orientation (side := side)) :=
  ⟨finrank_euclideanSpace_fin, fun f =>
    ⟨IdealRealization.planeFace side f, fun _ hp => IdealRealization.planeFace_of_mem f hp,
      IdealRealization.contMDiffOn_planeFace f,
      fun _ hp => IdealRealization.exists_basis_mfderivWithin_planeFace f hp⟩⟩

/-- The tautological triangulation of a glued space is not smooth for the reversed
orientation. -/
theorem not_isSmooth_neg_ofSide [Finite F] [Nonempty F] [hs : Fact (SideLeTwo side)]
    (hsurj : ∀ e : E, ∃ f k, side f k = e) :
    ¬ (IdealTriangulation.ofSide side hsurj hs.out).IsSmooth (𝓡∂ 2)
      (-IdealRealization.orientation (side := side)) :=
  not_isSmooth_neg (ofSide_isSmooth hsurj)

end Glued

/-- Every finite gluing pattern of triangles in which each edge is one or two sides is the
pattern of a smooth ideal triangulation of an oriented smooth surface with boundary; it is not
smooth for the reversed orientation. -/
theorem exists_isSmooth_of_pattern {F E : Type} [Finite F] [Nonempty F] (side : F → Fin 3 → E)
    (hsurj : ∀ e : E, ∃ f k, side f k = e)
    (hle : ∀ p q r : F × Fin 3, side p.1 p.2 = side q.1 q.2 → side q.1 q.2 = side r.1 r.2 →
      p = q ∨ q = r ∨ p = r) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanHalfSpace 2) S)
      (_ : IsManifold (𝓡∂ 2) ∞ S) (o : Manifold.Orientation (𝓡∂ 2) S)
      (T : IdealTriangulation S F E),
      T.side = side ∧ T.IsSmooth (𝓡∂ 2) o ∧ ¬ T.IsSmooth (𝓡∂ 2) (-o) := by
  have hs : Fact (SideLeTwo side) := ⟨hle⟩
  exact ⟨IdealRealization side, inferInstance, inferInstance, inferInstance,
    IdealRealization.orientation, IdealTriangulation.ofSide side hsurj hs.out, rfl,
    ofSide_isSmooth hsurj, not_isSmooth_neg_ofSide hsurj⟩

/-- The once-punctured torus: two triangles whose sides carry the labels `0, 1, 2` in the same
cyclic order are the faces of a smooth ideal triangulation of an oriented surface. -/
theorem exists_isSmooth_puncturedTorus :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanHalfSpace 2) S)
      (_ : IsManifold (𝓡∂ 2) ∞ S) (o : Manifold.Orientation (𝓡∂ 2) S)
      (T : IdealTriangulation S (Fin 2) (Fin 3)),
      T.side = ![![0, 1, 2], ![0, 1, 2]] ∧ T.IsSmooth (𝓡∂ 2) o ∧ ¬ T.IsSmooth (𝓡∂ 2) (-o) :=
  exists_isSmooth_of_pattern _ (by decide) (by decide)

/-- The thrice-punctured sphere: two triangles whose sides carry the labels `0, 1, 2` in
opposite cyclic orders are the faces of a smooth ideal triangulation of an oriented surface. -/
theorem exists_isSmooth_puncturedSphere :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanHalfSpace 2) S)
      (_ : IsManifold (𝓡∂ 2) ∞ S) (o : Manifold.Orientation (𝓡∂ 2) S)
      (T : IdealTriangulation S (Fin 2) (Fin 3)),
      T.side = ![![0, 1, 2], ![0, 2, 1]] ∧ T.IsSmooth (𝓡∂ 2) o ∧ ¬ T.IsSmooth (𝓡∂ 2) (-o) :=
  exists_isSmooth_of_pattern _ (by decide) (by decide)

/-- The square cut by a diagonal: two triangles with a common side `0` and four boundary sides
are the faces of a smooth ideal triangulation of an oriented surface with boundary. -/
theorem exists_isSmooth_square :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanHalfSpace 2) S)
      (_ : IsManifold (𝓡∂ 2) ∞ S) (o : Manifold.Orientation (𝓡∂ 2) S)
      (T : IdealTriangulation S (Fin 2) (Fin 5)),
      T.side = ![![1, 2, 0], ![0, 3, 4]] ∧ T.IsSmooth (𝓡∂ 2) o ∧ ¬ T.IsSmooth (𝓡∂ 2) (-o) :=
  exists_isSmooth_of_pattern _ (by decide) (by decide)

/-- The ideal triangle itself, with its three boundary sides. -/
theorem exists_isSmooth_triangle :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanHalfSpace 2) S)
      (_ : IsManifold (𝓡∂ 2) ∞ S) (o : Manifold.Orientation (𝓡∂ 2) S)
      (T : IdealTriangulation S Unit (Fin 3)),
      T.side = (fun _ k => k) ∧ T.IsSmooth (𝓡∂ 2) o ∧ ¬ T.IsSmooth (𝓡∂ 2) (-o) :=
  exists_isSmooth_of_pattern _ (fun e => ⟨(), e, rfl⟩) (by decide)

/-! ### A triangulation which is not smooth up to a side -/

/-- The map of the triangle `(x₀, x₁, x₂) ↦ (x₀ / (1 + √x₂), x₁ / (1 + √x₂), √x₂)`: it moves
every point along the line through it and the vertex `2`, and replaces the barycentric
coordinate at that vertex by its square root. -/
noncomputable def rootFun (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 0 / (1 + √(x 2)), x 1 / (1 + √(x 2)), √(x 2)]

/-- The inverse map `(y₀, y₁, y₂) ↦ (y₀ (1 + y₂), y₁ (1 + y₂), y₂ ^ 2)`. -/
def squareFun (y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![y 0 * (1 + y 2), y 1 * (1 + y 2), y 2 ^ 2]

/-- The map `rootFun` sends the ideal triangle into itself. -/
theorem rootFun_mem {x : Fin 3 → ℝ} (hx : x ∈ idealTriangle) : rootFun x ∈ idealTriangle := by
  have h0 := idealTriangle_nonneg hx
  have h1 := idealTriangle_lt_one hx
  have hs := idealTriangle_sum_three hx
  have hr0 : 0 ≤ √(x 2) := Real.sqrt_nonneg _
  have hr2 : √(x 2) * √(x 2) = x 2 := Real.mul_self_sqrt (h0 2)
  have hr1 : √(x 2) < 1 := by
    by_contra hc
    push Not at hc
    nlinarith [h1 2]
  have hd : ∀ a : ℝ, 0 ≤ a → a / (1 + √(x 2)) ≤ a := fun a ha =>
    div_le_self ha (by linarith)
  rw [mem_idealTriangle_iff]
  refine ⟨fun i => ?_, ?_, fun i => ?_⟩
  · fin_cases i
    · exact div_nonneg (h0 0) (by linarith)
    · exact div_nonneg (h0 1) (by linarith)
    · exact hr0
  · change x 0 / (1 + √(x 2)) + x 1 / (1 + √(x 2)) + √(x 2) = 1
    field_simp
    nlinarith
  · fin_cases i
    · exact ((hd _ (h0 0)).trans_lt (h1 0)).ne
    · exact ((hd _ (h0 1)).trans_lt (h1 1)).ne
    · exact hr1.ne

/-- The map `squareFun` sends the ideal triangle into itself. -/
theorem squareFun_mem {y : Fin 3 → ℝ} (hy : y ∈ idealTriangle) : squareFun y ∈ idealTriangle := by
  have h0 := idealTriangle_nonneg hy
  have h1 := idealTriangle_lt_one hy
  have hs := idealTriangle_sum_three hy
  rw [mem_idealTriangle_iff]
  refine ⟨fun i => ?_, ?_, fun i => ?_⟩
  · fin_cases i
    · exact mul_nonneg (h0 0) (by linarith [h0 2])
    · exact mul_nonneg (h0 1) (by linarith [h0 2])
    · exact sq_nonneg _
  · change y 0 * (1 + y 2) + y 1 * (1 + y 2) + y 2 ^ 2 = 1
    have : y 0 + y 1 = 1 - y 2 := by linarith
    calc y 0 * (1 + y 2) + y 1 * (1 + y 2) + y 2 ^ 2 = (y 0 + y 1) * (1 + y 2) + y 2 ^ 2 := by ring
      _ = 1 := by rw [this]; ring
  · fin_cases i
    · change y 0 * (1 + y 2) ≠ 1
      refine ne_of_lt ?_
      nlinarith [h0 0, h0 1, h0 2, h1 0, h1 2, mul_nonneg (h0 0) (h0 2), mul_nonneg (h0 1) (h0 2),
        mul_nonneg (h0 2) (h0 2)]
    · change y 1 * (1 + y 2) ≠ 1
      refine ne_of_lt ?_
      nlinarith [h0 0, h0 1, h0 2, h1 1, h1 2, mul_nonneg (h0 0) (h0 2), mul_nonneg (h0 1) (h0 2),
        mul_nonneg (h0 2) (h0 2)]
    · change y 2 ^ 2 ≠ 1
      refine ne_of_lt ?_
      nlinarith [h0 2, h1 2]

/-- On the ideal triangle, `squareFun` undoes `rootFun`. -/
theorem squareFun_rootFun {x : Fin 3 → ℝ} (hx : x ∈ idealTriangle) :
    squareFun (rootFun x) = x := by
  have h2 := idealTriangle_nonneg hx 2
  have hne : (1 : ℝ) + √(x 2) ≠ 0 := by positivity
  funext i
  fin_cases i
  · change x 0 / (1 + √(x 2)) * (1 + √(x 2)) = x 0
    exact div_mul_cancel₀ _ hne
  · change x 1 / (1 + √(x 2)) * (1 + √(x 2)) = x 1
    exact div_mul_cancel₀ _ hne
  · change √(x 2) ^ 2 = x 2
    exact Real.sq_sqrt h2

/-- On the ideal triangle, `rootFun` undoes `squareFun`. -/
theorem rootFun_squareFun {y : Fin 3 → ℝ} (hy : y ∈ idealTriangle) :
    rootFun (squareFun y) = y := by
  have h2 := idealTriangle_nonneg hy 2
  have hne : (1 : ℝ) + y 2 ≠ 0 := by positivity
  have hr : √(y 2 ^ 2) = y 2 := Real.sqrt_sq h2
  funext i
  fin_cases i
  · change y 0 * (1 + y 2) / (1 + √(y 2 ^ 2)) = y 0
    rw [hr]
    exact mul_div_cancel_right₀ _ hne
  · change y 1 * (1 + y 2) / (1 + √(y 2 ^ 2)) = y 1
    rw [hr]
    exact mul_div_cancel_right₀ _ hne
  · exact hr

/-- A homeomorphism of the ideal triangle onto itself which preserves every side, is smooth in
the open triangle, and is not differentiable at the points of the side `0`. -/
noncomputable def rootShear : idealTriangle ≃ₜ idealTriangle where
  toFun x := ⟨rootFun x, rootFun_mem x.2⟩
  invFun y := ⟨squareFun y, squareFun_mem y.2⟩
  left_inv x := Subtype.ext (squareFun_rootFun x.2)
  right_inv y := Subtype.ext (rootFun_squareFun y.2)
  continuous_toFun := by
    have hc : ∀ i : Fin 3, Continuous fun x : idealTriangle => (x : Fin 3 → ℝ) i := fun i =>
      (continuous_apply i).comp continuous_subtype_val
    have hd : Continuous fun x : idealTriangle => 1 + √((x : Fin 3 → ℝ) 2) :=
      continuous_const.add (Real.continuous_sqrt.comp (hc 2))
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    fin_cases i
    · exact (hc 0).div hd fun x => by positivity
    · exact (hc 1).div hd fun x => by positivity
    · exact Real.continuous_sqrt.comp (hc 2)
  continuous_invFun := by
    have hc : ∀ i : Fin 3, Continuous fun y : idealTriangle => (y : Fin 3 → ℝ) i := fun i =>
      (continuous_apply i).comp continuous_subtype_val
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    fin_cases i
    · exact (hc 0).mul (continuous_const.add (hc 2))
    · exact (hc 1).mul (continuous_const.add (hc 2))
    · exact (hc 2).pow 2

/-- The map `rootFun` preserves the vanishing of each barycentric coordinate: it sends every
side of the triangle into itself. -/
theorem rootFun_eq_zero {x : Fin 3 → ℝ} {i : Fin 3} (h : x i = 0) : rootFun x i = 0 := by
  fin_cases i
  · change x 0 / (1 + √(x 2)) = 0
    change x 0 = 0 at h
    rw [h, zero_div]
  · change x 1 / (1 + √(x 2)) = 0
    change x 1 = 0 at h
    rw [h, zero_div]
  · change √(x 2) = 0
    change x 2 = 0 at h
    rw [h, Real.sqrt_zero]

/-- The map `squareFun` preserves the vanishing of each barycentric coordinate. -/
theorem squareFun_eq_zero {y : Fin 3 → ℝ} {i : Fin 3} (h : y i = 0) : squareFun y i = 0 := by
  fin_cases i
  · change y 0 * (1 + y 2) = 0
    change y 0 = 0 at h
    rw [h, zero_mul]
  · change y 1 * (1 + y 2) = 0
    change y 1 = 0 at h
    rw [h, zero_mul]
  · change y 2 ^ 2 = 0
    change y 2 = 0 at h
    rw [h]
    norm_num

/-- The three sides of a single triangle carry three different labels. -/
theorem triangleSide_le_two : SideLeTwo triangleSide := by
  intro p q r
  revert p q r
  decide

/-- The homeomorphism of the glued space of one triangle induced by `rootShear`. -/
noncomputable def rootHomeomorph :
    IdealRealization triangleSide ≃ₜ IdealRealization triangleSide where
  toFun := IdealRealization.lift (fun f x => IdealRealization.mk triangleSide f (rootShear x))
    fun p q h => absurd h (not_sideGlued_triangleSide p q)
  invFun := IdealRealization.lift
    (fun f x => IdealRealization.mk triangleSide f (rootShear.symm x))
    fun p q h => absurd h (not_sideGlued_triangleSide p q)
  left_inv := by
    rintro ⟨f, x⟩
    change IdealRealization.mk _ f (rootShear.symm (rootShear x)) = IdealRealization.mk _ f x
    rw [Homeomorph.symm_apply_apply]
  right_inv := by
    rintro ⟨f, x⟩
    change IdealRealization.mk _ f (rootShear (rootShear.symm x)) = IdealRealization.mk _ f x
    rw [Homeomorph.apply_symm_apply]
  continuous_toFun := IdealRealization.continuous_lift _ fun f =>
    (IdealRealization.continuous_mk triangleSide f).comp rootShear.continuous
  continuous_invFun := IdealRealization.continuous_lift _ fun f =>
    (IdealRealization.continuous_mk triangleSide f).comp rootShear.symm.continuous

/-- The triangle, triangulated by itself through the homeomorphism `rootShear`: the point `x`
of the triangle is sent to the point `rootShear x`. -/
noncomputable def rootTriangulation :
    IdealTriangulation (IdealRealization triangleSide) Unit (Fin 3) where
  side := triangleSide
  finite_faces := inferInstance
  side_surjective e := ⟨(), e, rfl⟩
  side_le_two := triangleSide_le_two
  toHomeomorph := rootHomeomorph

/-- The face map of `rootTriangulation` is `rootShear`, followed by the inclusion of the
triangle in the glued space. -/
theorem rootTriangulation_faceMap (x : idealTriangle) :
    rootTriangulation.faceMap () x = IdealRealization.mk triangleSide () (rootShear x) :=
  rfl

/-- The edges of `rootTriangulation` are the sides of the triangle. -/
theorem rootTriangulation_edgeSet (e : Fin 3) :
    rootTriangulation.edgeSet e
      = (IdealTriangulation.ofSide triangleSide (fun e => ⟨(), e, rfl⟩)
          triangleSide_le_two).edgeSet e := by
  ext s
  constructor
  · rintro ⟨f, k, x, he, hx, rfl⟩
    exact ⟨f, k, rootShear x, he, rootFun_eq_zero hx, rfl⟩
  · rintro ⟨f, k, x, he, hx, rfl⟩
    refine ⟨f, k, rootShear.symm x, he, squareFun_eq_zero hx, ?_⟩
    rw [rootTriangulation_faceMap, Homeomorph.apply_symm_apply]
    rfl

/-- The square root is not differentiable at `0` from the right. -/
theorem not_differentiableWithinAt_sqrt :
    ¬ DifferentiableWithinAt ℝ (fun t : ℝ => √t) (Set.Icc 0 (1 / 4)) 0 := by
  intro h
  have hu : UniqueDiffWithinAt ℝ (Set.Icc (0 : ℝ) (1 / 4)) 0 :=
    uniqueDiffOn_Icc (by norm_num) 0 (Set.left_mem_Icc.2 (by norm_num))
  have h1 := HasDerivWithinAt.mul h.hasDerivWithinAt h.hasDerivWithinAt
  have h2 : HasDerivWithinAt (fun t : ℝ => t) _ (Set.Icc 0 (1 / 4)) 0 :=
    h1.congr (fun t ht => (Real.mul_self_sqrt ht.1).symm) (Real.mul_self_sqrt le_rfl).symm
  have h3 := hu.eq_deriv _ h2 (hasDerivWithinAt_id 0 _)
  simp at h3

/-- The map `rootFun` read in the plane through `Surface.planeToTriangle`. -/
noncomputable def planeRoot (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[p 0 / (1 + √(p 1)), √(p 1)]

/-- The map `planeRoot` is `rootFun` read in the plane. -/
theorem planeToTriangle_planeRoot {p : EuclideanSpace ℝ (Fin 2)}
    (hp : planeToTriangle p ∈ idealTriangle) :
    planeToTriangle (planeRoot p) = rootFun (planeToTriangle p) := by
  have h1 : 0 ≤ p 1 := idealTriangle_nonneg hp 2
  have hr := Real.mul_self_sqrt h1
  funext i
  fin_cases i
  · change 1 - p 0 / (1 + √(p 1)) - √(p 1) = (1 - p 0 - p 1) / (1 + √(p 1))
    field_simp
    nlinarith
  · rfl
  · rfl

/-- The map `planeRoot` sends the plane triangle minus its vertices into itself. -/
theorem planeRoot_mem {p : EuclideanSpace ℝ (Fin 2)} (hp : planeToTriangle p ∈ idealTriangle) :
    planeToTriangle (planeRoot p) ∈ idealTriangle := by
  rw [planeToTriangle_planeRoot hp]
  exact rootFun_mem hp

/-- The map `planeRoot` is continuous. -/
theorem continuous_planeRoot : Continuous planeRoot := by
  have hc : ∀ i : Fin 2, Continuous fun p : EuclideanSpace ℝ (Fin 2) => p i := fun i =>
    (EuclideanSpace.proj i).continuous
  have hd : Continuous fun p : EuclideanSpace ℝ (Fin 2) => 1 + √(p 1) :=
    continuous_const.add (Real.continuous_sqrt.comp (hc 1))
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact (hc 0).div hd fun p => by positivity
  · exact Real.continuous_sqrt.comp (hc 1)

/-- The face map of `rootTriangulation`, read in the plane. -/
theorem rootTriangulation_faceMap_plane {p : EuclideanSpace ℝ (Fin 2)}
    (hp : planeToTriangle p ∈ idealTriangle) :
    rootTriangulation.faceMap () ⟨planeToTriangle p, hp⟩
      = IdealRealization.planeFace triangleSide () (planeRoot p) := by
  rw [IdealRealization.planeFace_of_mem () (planeRoot_mem hp), rootTriangulation_faceMap]
  congr 1
  exact Subtype.ext (planeToTriangle_planeRoot hp).symm

/-- The triangulation `rootTriangulation` is not smooth, for any orientation: its face map is
not differentiable at the middle of the side `0`. -/
theorem not_isSmooth_rootTriangulation [Fact (SideLeTwo triangleSide)]
    (o : Manifold.Orientation (𝓡∂ 2) (IdealRealization triangleSide)) :
    ¬ rootTriangulation.IsSmooth (𝓡∂ 2) o := by
  rintro ⟨hd, hg⟩
  obtain ⟨g, hgf, hgs, -⟩ := hg ()
  have hgp : ∀ p, planeToTriangle p ∈ idealTriangle →
      g p = IdealRealization.planeFace triangleSide () (planeRoot p) := fun p hp => by
    rw [hgf p hp, rootTriangulation_faceMap_plane hp]
  have hp₀ : planeToTriangle (!₂[1 / 2, 0] : EuclideanSpace ℝ (Fin 2)) ∈ idealTriangle := by
    rw [mem_idealTriangle_iff]
    refine ⟨fun i => ?_, ?_, fun i => ?_⟩
    · fin_cases i <;> simp [planeToTriangle]
      norm_num
    · simp [planeToTriangle]
    · fin_cases i <;> simp [planeToTriangle]
  have hfix : planeRoot (!₂[1 / 2, 0] : EuclideanSpace ℝ (Fin 2)) = !₂[1 / 2, 0] := by
    ext i
    fin_cases i <;> simp [planeRoot]
  obtain ⟨Φ, hΦ, hev⟩ :=
    IdealRealization.exists_isPosAffine_planeFace (side := triangleSide) () hp₀
  obtain ⟨ψ, hψ, hψΦ⟩ := hΦ.exists_leftInverse
  have htend : Filter.Tendsto planeRoot
      (𝓝[planeToTriangle ⁻¹' idealTriangle] (!₂[1 / 2, 0] : EuclideanSpace ℝ (Fin 2)))
      (𝓝[planeToTriangle ⁻¹' idealTriangle] (!₂[1 / 2, 0] : EuclideanSpace ℝ (Fin 2))) := by
    have h := continuous_planeRoot.continuousWithinAt.tendsto_nhdsWithin
      (s := planeToTriangle ⁻¹' idealTriangle) (t := planeToTriangle ⁻¹' idealTriangle)
      (x := (!₂[1 / 2, 0] : EuclideanSpace ℝ (Fin 2))) fun p hp => planeRoot_mem hp
    rwa [hfix] at h
  have e0 : g !₂[1 / 2, 0] = IdealRealization.planeFace triangleSide () !₂[1 / 2, 0] := by
    rw [hgp _ hp₀, hfix]
  have hev' : ∀ᶠ p in 𝓝[planeToTriangle ⁻¹' idealTriangle]
      (!₂[1 / 2, 0] : EuclideanSpace ℝ (Fin 2)),
      (extChartAt (𝓡∂ 2) (g !₂[1 / 2, 0]) ∘ g) p = Φ (planeRoot p) := by
    filter_upwards [htend.eventually hev, self_mem_nhdsWithin] with p hp hpD
    change (extChartAt (𝓡∂ 2) (g !₂[1 / 2, 0])) (g p) = _
    rw [e0, hgp p hpD]
    exact hp
  have h1 : ContDiffWithinAt ℝ ∞ (extChartAt (𝓡∂ 2) (g !₂[1 / 2, 0]) ∘ g)
      (planeToTriangle ⁻¹' idealTriangle) !₂[1 / 2, 0] :=
    contMDiffWithinAt_iff_contDiffWithinAt.1 (contMDiffWithinAt_iff_target.1 (hgs _ hp₀)).2
  have h2 : ContDiffWithinAt ℝ ∞ (fun p => Φ (planeRoot p))
      (planeToTriangle ⁻¹' idealTriangle) !₂[1 / 2, 0] :=
    h1.congr_of_eventuallyEq (hev'.mono fun p hp => hp.symm)
      (hev'.self_of_nhdsWithin hp₀).symm
  have h3 : ContDiffWithinAt ℝ ∞ planeRoot (planeToTriangle ⁻¹' idealTriangle) !₂[1 / 2, 0] := by
    have h := (hψ.contDiff ∞).contDiffAt.comp_contDiffWithinAt
      (!₂[1 / 2, 0] : EuclideanSpace ℝ (Fin 2)) h2
    simpa only [Function.comp_def, hψΦ] using h
  have h4 : DifferentiableWithinAt ℝ planeRoot (planeToTriangle ⁻¹' idealTriangle)
      !₂[1 / 2, 0] := h3.differentiableWithinAt (by simp)
  have hc : Differentiable ℝ fun t : ℝ => (!₂[1 / 2, t] : EuclideanSpace ℝ (Fin 2)) := by
    rw [differentiable_euclidean]
    intro i
    fin_cases i
    · exact differentiable_const _
    · exact differentiable_id
  have hmaps : Set.MapsTo (fun t : ℝ => (!₂[1 / 2, t] : EuclideanSpace ℝ (Fin 2)))
      (Set.Icc 0 (1 / 4)) (planeToTriangle ⁻¹' idealTriangle) := by
    intro t ht
    change planeToTriangle !₂[1 / 2, t] ∈ idealTriangle
    rw [mem_idealTriangle_iff]
    have h0 := ht.1
    have h1 := ht.2
    refine ⟨fun i => ?_, ?_, fun i => ?_⟩
    · fin_cases i <;> simp [planeToTriangle] <;> linarith
    · simp [planeToTriangle]; ring
    · fin_cases i <;> simp [planeToTriangle] <;> intro h <;> linarith
  have h5 : DifferentiableWithinAt ℝ
      (fun t : ℝ => planeRoot (!₂[1 / 2, t] : EuclideanSpace ℝ (Fin 2))) (Set.Icc 0 (1 / 4)) 0 :=
    DifferentiableWithinAt.comp (g := planeRoot)
      (f := fun t : ℝ => (!₂[1 / 2, t] : EuclideanSpace ℝ (Fin 2))) (0 : ℝ) h4
      (hc 0).differentiableWithinAt hmaps
  have h6 := (differentiableWithinAt_euclidean.1 h5) 1
  exact not_differentiableWithinAt_sqrt h6

/-- The face map of `rootTriangulation`, read in the plane, is smooth on the open triangle. -/
theorem contMDiffOn_rootTriangulation [Fact (SideLeTwo triangleSide)] :
    ∃ g : EuclideanSpace ℝ (Fin 2) → IdealRealization triangleSide,
      (∀ (p : EuclideanSpace ℝ (Fin 2)) (hp : planeToTriangle p ∈ idealTriangle),
        g p = rootTriangulation.faceMap () ⟨planeToTriangle p, hp⟩) ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞ g
        {p | ∀ i, 0 < planeToTriangle p i} := by
  refine ⟨fun p => IdealRealization.planeFace triangleSide () (planeRoot p),
    fun p hp => (rootTriangulation_faceMap_plane hp).symm, ?_⟩
  have hroot : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      planeRoot {p | ∀ i, 0 < planeToTriangle p i} := by
    rw [contMDiffOn_iff_contDiffOn]
    intro p hp
    have hp1 : (0 : ℝ) < p 1 := hp 2
    have hc : ∀ i : Fin 2, ContDiffAt ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) => p i) p := fun i =>
      contDiffAt_euclidean.1 contDiffAt_id i
    have hs : ContDiffAt ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) => √(p 1)) p :=
      (hc 1).sqrt hp1.ne'
    refine ContDiffAt.contDiffWithinAt ?_
    rw [contDiffAt_euclidean]
    intro i
    fin_cases i
    · exact (hc 0).div (contDiffAt_const.add hs) (by positivity)
    · exact hs
  exact (IdealRealization.contMDiffOn_planeFace ()).comp hroot fun p hp =>
    planeRoot_mem (planeToTriangle_mem_of_pos hp)

/-- Smoothness is asked of the face maps up to the sides.  The triangle carries, besides its
smooth triangulation by itself, a triangulation with the same sides and the same edges whose
face map is smooth on the open triangle, and which is not smooth for any orientation. -/
theorem exists_not_isSmooth_of_edgeSet_eq :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanHalfSpace 2) S)
      (_ : IsManifold (𝓡∂ 2) ∞ S) (o : Manifold.Orientation (𝓡∂ 2) S)
      (T T' : IdealTriangulation S Unit (Fin 3)),
      T.IsSmooth (𝓡∂ 2) o ∧ T'.side = T.side ∧ (∀ e, T'.edgeSet e = T.edgeSet e) ∧
      (∃ g : EuclideanSpace ℝ (Fin 2) → S,
        (∀ (p : EuclideanSpace ℝ (Fin 2)) (hp : planeToTriangle p ∈ idealTriangle),
          g p = T'.faceMap () ⟨planeToTriangle p, hp⟩) ∧
        ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞ g
          {p | ∀ i, 0 < planeToTriangle p i}) ∧
      ∀ o', ¬ T'.IsSmooth (𝓡∂ 2) o' := by
  have hs : Fact (SideLeTwo triangleSide) := ⟨triangleSide_le_two⟩
  exact ⟨IdealRealization triangleSide, inferInstance, inferInstance, inferInstance,
    IdealRealization.orientation,
    IdealTriangulation.ofSide triangleSide (fun e => ⟨(), e, rfl⟩) triangleSide_le_two,
    rootTriangulation, ofSide_isSmooth _, rfl, rootTriangulation_edgeSet,
    contMDiffOn_rootTriangulation, not_isSmooth_rootTriangulation⟩

/-- The triangle, triangulated by itself through the inverse of `rootShear`: the point `x` of the
triangle is sent to the point `rootShear.symm x`. -/
noncomputable def squareTriangulation :
    IdealTriangulation (IdealRealization triangleSide) Unit (Fin 3) where
  side := triangleSide
  finite_faces := inferInstance
  side_surjective e := ⟨(), e, rfl⟩
  side_le_two := triangleSide_le_two
  toHomeomorph := rootHomeomorph.symm

/-- The map `squareFun` read in the plane through `Surface.planeToTriangle`. -/
noncomputable def planeSquare (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[p 0 * (1 + p 1), p 1 ^ 2]

/-- The map `planeSquare` is `squareFun` read in the plane. -/
theorem planeToTriangle_planeSquare (p : EuclideanSpace ℝ (Fin 2)) :
    planeToTriangle (planeSquare p) = squareFun (planeToTriangle p) := by
  funext i
  fin_cases i
  · change 1 - p 0 * (1 + p 1) - p 1 ^ 2 = (1 - p 0 - p 1) * (1 + p 1)
    ring
  · rfl
  · rfl

/-- The map `planeSquare` sends the plane triangle minus its vertices into itself. -/
theorem planeSquare_mem {p : EuclideanSpace ℝ (Fin 2)} (hp : planeToTriangle p ∈ idealTriangle) :
    planeToTriangle (planeSquare p) ∈ idealTriangle := by
  rw [planeToTriangle_planeSquare]
  exact squareFun_mem hp

/-- The map `planeSquare` is smooth. -/
theorem contDiff_planeSquare : ContDiff ℝ ∞ planeSquare := by
  have hc : ∀ i : Fin 2, ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 2) => p i := fun i =>
    contDiff_euclidean.1 contDiff_id i
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact (hc 0).mul (contDiff_const.add (hc 1))
  · exact (hc 1).pow 2

/-- The face map of `squareTriangulation`, read in the plane. -/
theorem squareTriangulation_faceMap_plane {p : EuclideanSpace ℝ (Fin 2)}
    (hp : planeToTriangle p ∈ idealTriangle) :
    squareTriangulation.faceMap () ⟨planeToTriangle p, hp⟩
      = IdealRealization.planeFace triangleSide () (planeSquare p) := by
  rw [IdealRealization.planeFace_of_mem () (planeSquare_mem hp)]
  change IdealRealization.mk triangleSide () (rootShear.symm ⟨planeToTriangle p, hp⟩) = _
  congr 1
  exact Subtype.ext (planeToTriangle_planeSquare p).symm

/-- Immersion is asked up to the sides.  The face map of `squareTriangulation` is smooth on the
triangle minus its vertices, sides included, but its differential is not injective at the
middle of the side opposite to the vertex `2`, so the triangulation is not smooth for any
orientation. -/
theorem contMDiffOn_and_not_isSmooth_squareTriangulation [Fact (SideLeTwo triangleSide)] :
    (∃ g : EuclideanSpace ℝ (Fin 2) → IdealRealization triangleSide,
      (∀ (p : EuclideanSpace ℝ (Fin 2)) (hp : planeToTriangle p ∈ idealTriangle),
        g p = squareTriangulation.faceMap () ⟨planeToTriangle p, hp⟩) ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞ g
        (planeToTriangle ⁻¹' idealTriangle)) ∧
    ∀ o : Manifold.Orientation (𝓡∂ 2) (IdealRealization triangleSide),
      ¬ squareTriangulation.IsSmooth (𝓡∂ 2) o := by
  have hF := IdealRealization.contMDiffOn_planeFace (side := triangleSide) ()
  have hsm : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      planeSquare (planeToTriangle ⁻¹' idealTriangle) :=
    contDiff_planeSquare.contMDiff.contMDiffOn
  have hmaps : Set.MapsTo planeSquare (planeToTriangle ⁻¹' idealTriangle)
      (planeToTriangle ⁻¹' idealTriangle) := fun p hp => planeSquare_mem hp
  refine ⟨⟨fun p => IdealRealization.planeFace triangleSide () (planeSquare p),
    fun p hp => (squareTriangulation_faceMap_plane hp).symm, hF.comp hsm hmaps⟩, ?_⟩
  rintro o ⟨hd, hg⟩
  obtain ⟨g, hgf, -, hgb⟩ := hg ()
  set D := planeToTriangle ⁻¹' idealTriangle with hD
  set p₀ : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2, 0] with hp₀def
  have hp₀ : p₀ ∈ D := by
    change planeToTriangle !₂[1 / 2, 0] ∈ idealTriangle
    rw [mem_idealTriangle_iff]
    refine ⟨fun i => ?_, ?_, fun i => ?_⟩
    · fin_cases i <;> simp [planeToTriangle]
      norm_num
    · simp [planeToTriangle]
    · fin_cases i <;> simp [planeToTriangle]
  have heq : ∀ p ∈ D, g p = IdealRealization.planeFace triangleSide () (planeSquare p) :=
    fun p hp => (hgf p hp).trans (squareTriangulation_faceMap_plane hp)
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) D p₀ :=
    (uniqueDiffOn_planeTriangle _ hp₀).uniqueMDiffWithinAt
  have hS := contDiff_planeSquare.differentiable (by simp) p₀
  obtain ⟨b, hb, -⟩ := hgb p₀ hp₀
  have hcomp : ∀ v : EuclideanSpace ℝ (Fin 2),
      mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) g D p₀ v =
      mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2)
        (IdealRealization.planeFace triangleSide ()) D (planeSquare p₀)
        (fderiv ℝ planeSquare p₀ v) := fun v => by
    rw [mfderivWithin_congr heq (heq p₀ hp₀)]
    change mfderivWithin _ _ (IdealRealization.planeFace triangleSide () ∘ planeSquare) D p₀ v = _
    rw [mfderivWithin_comp p₀ ((hF _ (hmaps hp₀)).mdifferentiableWithinAt (by simp))
      (hS.mdifferentiableAt.mdifferentiableWithinAt) hmaps hu]
    rw [mfderivWithin_eq_mfderiv hu hS.mdifferentiableAt, mfderiv_eq_fderiv]
    rfl
  have hder : fderiv ℝ planeSquare p₀ (EuclideanSpace.single 1 1) =
      (1 / 2 : ℝ) • fderiv ℝ planeSquare p₀ (EuclideanSpace.single 0 1) := by
    have h0 : ∀ i : Fin 2, HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 2) => p i)
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) p₀ := fun i =>
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
    ext i
    have hi : ∀ v, fderiv ℝ planeSquare p₀ v i =
        fderiv ℝ (fun p => planeSquare p i) p₀ v := fun v => by
      exact (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => L v)
        (((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt).comp p₀
          hS.hasFDerivAt).fderiv).symm
    rw [PiLp.smul_apply, hi, hi]
    fin_cases i
    · change fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 2) => p 0 * (1 + p 1)) p₀ _ =
        (1 / 2 : ℝ) • fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 2) => p 0 * (1 + p 1)) p₀ _
      rw [((h0 0).fun_mul ((h0 1).const_add 1)).fderiv]
      simp [hp₀def]
    · change fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 2) => p 1 ^ 2) p₀ _ =
        (1 / 2 : ℝ) • fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 2) => p 1 ^ 2) p₀ _
      rw [((h0 1).pow 2).fderiv]
      simp [hp₀def]
  have hb1 : b 1 = (1 / 2 : ℝ) • b 0 := by
    rw [hb 1, hb 0]
    change mfderivWithin _ _ g D p₀ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) =
      (1 / 2 : ℝ) • mfderivWithin _ _ g D p₀ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    rw [hcomp, hcomp, hder]
    exact (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2)
      (IdealRealization.planeFace triangleSide ()) D (planeSquare p₀)).map_smul (1 / 2 : ℝ) _
  have h := congrArg (fun v => b.repr v 1) hb1
  simp at h

end IdealTriangulationSmoothSanity

end Surface
