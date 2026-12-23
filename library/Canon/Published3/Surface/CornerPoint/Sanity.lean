/-
Tests for the marked points at the corners of the faces of an ideal triangulation.
-/
import Canon.Published3.Surface.CornerPoint
import Canon.Lemmas.Links3.Surface.CornerPoint
import Canon.Lemmas.Surface.PuncturedTriangulation
import Canon.Surface.IdealTriangulation.Vertex
import Canon.Surface.IdealTriangulation.Witnesses.Square

/-!
# Tests for the marked points at the corners of ideal triangles

* In a compact Hausdorff surface with finitely many marked points there is exactly one marked point
  at every corner, and every marked point that is not isolated is at some corner.
* Glued corners have the same marked point, which depends only on the ideal vertex.
* For a triangulation of the closed surface by closed triangles the marked points are the images of
  the corners.
* The six corners of the two triangles of a square with its diagonal.
-/

namespace Published3.CornerPointSanity

open Filter Topology Surface Surface.IdealTriangulation

variable {M F E : Type*} [TopologicalSpace M] {P : Set M}

/-- There is exactly one marked point at every corner, in a compact Hausdorff space with finitely
many marked points. -/
theorem existsUnique_isCornerPoint [CompactSpace M] [T2Space M] (hP : P.Finite)
    (T : IdealTriangulation ↥Pᶜ F E) (f : F) (k : Fin 3) :
    ∃! p, IsCornerPoint T f k p ∧ p ∈ P := by
  have := Links.CornerPoint.neBot_corner k
  obtain ⟨p, hp, h⟩ := Links.CornerPoint.exists_tendsto_faceMap T hP f k
  exact ⟨p, ⟨h, hp⟩, fun q hq => tendsto_nhds_unique hq.1 h⟩

/-- A corner has at most one marked point. -/
theorem eq_of_isCornerPoint [T2Space M] {T : IdealTriangulation ↥Pᶜ F E} {f : F} {k : Fin 3}
    {p q : M} (hp : IsCornerPoint T f k p) (hq : IsCornerPoint T f k q) : p = q :=
  have := Links.CornerPoint.neBot_corner k
  tendsto_nhds_unique hp hq

/-- Every marked point that is not isolated is at a corner of some face. -/
theorem exists_isCornerPoint [CompactSpace M] [T2Space M] (hP : P.Finite)
    (T : IdealTriangulation ↥Pᶜ F E) {p : M} (hp : p ∈ P) (hcl : p ∈ closure Pᶜ) :
    ∃ f k, IsCornerPoint T f k p :=
  Links.CornerPoint.exists_tendsto_faceMap_of_mem T hP hp hcl

/-- If the face maps extend continuously to the closed triangles, then the marked points are the
images of the corners of the closed triangles. -/
theorem isCornerPoint_of_continuous {T : IdealTriangulation ↥Pᶜ F E} {f : F}
    {φ : stdSimplex ℝ (Fin 3) → M} (hφ : Continuous φ)
    (h : ∀ z, (T.faceMap f z : M) = φ (toSimplex z)) (k : Fin 3) :
    IsCornerPoint T f k (φ (triangleCorner k)) := by
  have h1 : Tendsto toSimplex (comap Subtype.val (𝓝 (Pi.single k 1 : Fin 3 → ℝ)))
      (𝓝 (triangleCorner k)) := tendsto_subtype_rng.2 tendsto_comap
  exact ((hφ.tendsto _).comp h1).congr fun z => (h z).symm

/-- A triangulation of the closed surface, by closed triangles whose corners go to the marked
points, has the images of the corners as the marked points at the corners. -/
theorem isCornerPoint_toIdealTriangulation (T : PuncturedIdealTriangulation M P F E) (f : F)
    (k : Fin 3) : IsCornerPoint T.toIdealTriangulation f k
      (T.toHomeomorph (ClosedRealization.mk T.side f (triangleCorner k))) :=
  isCornerPoint_of_continuous (φ := T.faceMap f) (T.continuous_faceMap f)
    (T.coe_toIdealTriangulation_faceMap f) k

/-- The points of a side tend to its start and to its end. -/
theorem tendsto_sideAt (k : Fin 3) {l : Filter ℝ} {a : ℝ} {x : Fin 3 → ℝ} (hl : l ≤ 𝓝 a)
    (hx : sideAt k a = x) : Tendsto (sideAt k) l (𝓝 x) := by
  have hc : Continuous (sideAt k) := by
    refine continuous_pi fun i => ?_
    unfold sideAt
    split_ifs <;> fun_prop
  exact hx ▸ (hc.tendsto a).mono_left hl

/-- Two corners that are glued to each other have the same marked point. -/
theorem isCornerPoint_of_cornerGlued [CompactSpace M] [T2Space M] (hP : P.Finite)
    {T : IdealTriangulation ↥Pᶜ F E} {a b : F × Fin 3} (h : CornerGlued T.side a b) {p : M} :
    IsCornerPoint T a.1 a.2 p ↔ IsCornerPoint T b.1 b.2 p := by
  obtain ⟨f, k⟩ := a
  obtain ⟨g, m⟩ := b
  obtain ⟨q, ⟨hq, -⟩, -⟩ := existsUnique_isCornerPoint hP T f k
  obtain ⟨r, ⟨hr, -⟩, -⟩ := existsUnique_isCornerPoint hP T g m
  suffices hqr : q = r by
    subst hqr
    exact ⟨fun hp => eq_of_isCornerPoint hq hp ▸ hr, fun hp => eq_of_isCornerPoint hr hp ▸ hq⟩
  -- the common side runs into both corners
  have hI : NeBot (comap (Subtype.val : Set.Ioo (0 : ℝ) 1 → ℝ) (𝓝 0)) := by
    refine mem_closure_iff_comap_neBot.1 ?_
    rw [closure_Ioo zero_ne_one]
    exact Set.left_mem_Icc.2 zero_le_one
  let u : Set.Ioo (0 : ℝ) 1 → idealTriangle := fun t => ⟨sideAt k t, sideAt_mem k t.2.1 t.2.2⟩
  let v : Set.Ioo (0 : ℝ) 1 → idealTriangle := fun t =>
    ⟨sideAt (m + 2) (1 - t), sideAt_mem _ (by linarith [t.2.2]) (by linarith [t.2.1])⟩
  have huv : ∀ t, T.faceMap f (u t) = T.faceMap g (v t) := fun t =>
    ((T.isSidePoint_faceMap_sideAt f k t.2.1 t.2.2).opposite h.1 h.2).eq
      (T.isSidePoint_faceMap_sideAt g (m + 2) (by linarith [t.2.2]) (by linarith [t.2.1]))
  have hu : Tendsto u (comap Subtype.val (𝓝 0)) (comap Subtype.val (𝓝 (Pi.single k 1))) :=
    tendsto_comap_iff.2 ((tendsto_sideAt k le_rfl (by
      funext i
      fin_cases k <;> fin_cases i <;> simp [sideAt])).comp tendsto_comap)
  have hv : Tendsto v (comap Subtype.val (𝓝 0)) (comap Subtype.val (𝓝 (Pi.single m 1))) := by
    refine tendsto_comap_iff.2 ((tendsto_sideAt (m + 2) (a := 1) le_rfl (by
      funext i
      fin_cases m <;> fin_cases i <;> simp [sideAt])).comp ?_)
    have h1 : Tendsto (fun t : ℝ => 1 - t) (𝓝 0) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_id (x := 𝓝 (0 : ℝ)))
    exact h1.comp tendsto_comap
  exact tendsto_nhds_unique (hq.comp hu)
    ((hr.comp hv).congr fun t => congrArg Subtype.val (huv t).symm)

/-- The marked point at a corner depends only on the ideal vertex. -/
theorem isCornerPoint_of_vertex_eq [CompactSpace M] [T2Space M] (hP : P.Finite)
    {T : IdealTriangulation ↥Pᶜ F E} {f g : F} {k l : Fin 3} (h : T.vertex f k = T.vertex g l)
    {p : M} : IsCornerPoint T f k p ↔ IsCornerPoint T g l p := by
  have key : ∀ a b : F × Fin 3, Relation.EqvGen (CornerGlued T.side) a b →
      (IsCornerPoint T a.1 a.2 p ↔ IsCornerPoint T b.1 b.2 p) := by
    intro a b hab
    induction hab with
    | rel a b h => exact isCornerPoint_of_cornerGlued hP h
    | refl a => exact Iff.rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
  exact key (f, k) (g, l) (Quot.eqvGen_exact h)

/-- The square with its diagonal from `(0, 0)` to `(1, 1)`: the marked points at the corners of the
triangle below the diagonal are `(0, 0)`, `(1, 0)` and `(1, 1)`, those of the triangle above it are
`(0, 0)`, `(1, 1)` and `(0, 1)`. -/
theorem isCornerPoint_square :
    (∀ k p, IsCornerPoint square 0 k p ↔ p = (![(0, 0), (1, 0), (1, 1)] : Fin 3 → _) k) ∧
      ∀ k p, IsCornerPoint square 1 k p ↔ p = (![(0, 0), (1, 1), (0, 1)] : Fin 3 → _) k := by
  have h : ∀ f k p, IsCornerPoint square f k p ↔ p = squareMap f (triangleCorner k) := by
    intro f k p
    have h1 : IsCornerPoint square f k (squareMap f (triangleCorner k)) :=
      isCornerPoint_of_continuous (continuous_squareMap f) (fun _ => rfl) k
    exact ⟨fun hp => eq_of_isCornerPoint hp h1, fun hp => hp ▸ h1⟩
  constructor
  · intro k p
    rw [h]
    refine Eq.congr_right (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
    · rw [(squareMap_zero _).1, triangleCorner_apply, triangleCorner_apply]
      fin_cases k <;> simp
    · rw [(squareMap_zero _).2, triangleCorner_apply]
      fin_cases k <;> simp
  · intro k p
    rw [h]
    refine Eq.congr_right (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
    · rw [(squareMap_one _).1, triangleCorner_apply]
      fin_cases k <;> simp
    · rw [(squareMap_one _).2, triangleCorner_apply, triangleCorner_apply]
      fin_cases k <;> simp

end Published3.CornerPointSanity
