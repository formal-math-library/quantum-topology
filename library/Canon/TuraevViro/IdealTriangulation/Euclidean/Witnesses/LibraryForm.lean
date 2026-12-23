/-
Ideal triangulations by truncated Euclidean tetrahedra as triangulations by glued tetrahedra.
-/
import Canon.Lemmas.ComparisonTheorems.IdealTriangulation.Cone
import Canon.Lemmas.ComparisonTheorems.IdealTriangulation.GluePerm
import Canon.TuraevViro.IdealTriangulation.Euclidean.Witnesses.StandardShape

/-!
# From truncated Euclidean tetrahedra to glued tetrahedra

The truncated tetrahedra of an ideal triangulation are replaced by those that are cut at `2 / 3`.
Since the shape of a hexagon depends only on the hexagon, the gluings are then given by bijections
of the vertices.
-/

namespace ComparisonTheorems.IdealTriangulation.EuclideanSanity

open Set Topology TuraevViro

section Height

variable {v w : AffineBasis (Fin 4) ℝ E3} {cut cut' : Fin 4 → E3 →ᵃ[ℝ] ℝ}

/-- The distance from a cutting plane in barycentric coordinates. -/
theorem height_eq_sum (y : E3) (b : Fin 4) :
    height v cut y b = ∑ d, v.coord d y * height v cut (v d) b := by
  rw [height, affine_apply_eq_sum v, Finset.sum_div]
  exact Finset.sum_congr rfl fun d _ => mul_div_assoc _ _ _

/-- The vertex that is cut off has the distance `-1` from its cutting plane. -/
theorem height_self (P : IsCut v cut) (b : Fin 4) : height v cut (v b) b = -1 := by
  rw [height, div_neg, div_self (P.1 b).ne]

/-- The distance from a cutting plane at a point of an edge. -/
theorem height_of_edge (P : IsCut v cut) {b d : Fin 4} (hbd : b ≠ d) {y : E3}
    (h : ∀ e, e ≠ b → e ≠ d → v.coord e y = 0) :
    height v cut y b = v.coord d y * height v cut (v d) b - v.coord b y := by
  rw [height_eq_sum, Fintype.sum_eq_add b d hbd fun e he => by rw [h e he.1 he.2, zero_mul],
    height_self P]
  ring

/-- If the corner on an edge has a counterpart in a second truncated tetrahedron, then the second
one is not cut off more of the corresponding edge. -/
theorem height_vertex_le (P : IsCut v cut) (Q : IsCut w cut') (σ : Equiv.Perm (Fin 4)) {b d : Fin 4}
    (hbd : b ≠ d) {y : E3} (hy : y ∈ solid w cut')
    (h : ∀ e, w.coord (σ e) y = v.coord e (corner v cut b d)) :
    height v cut (v d) b ≤ height w cut' (w (σ d)) (σ b) := by
  have h1 := (P.eq_corner_iff hbd).1 rfl
  have h2 := height_of_edge P hbd h1.1
  have h3 := height_of_edge Q (σ.injective.ne hbd) (y := y) fun e heb hed => by
    obtain ⟨e, rfl⟩ := σ.surjective e
    rw [h]
    exact h1.1 e (fun h => heb (congrArg σ h)) fun h => hed (congrArg σ h)
  have h4 : height v cut (corner v cut b d) b = 0 := by rw [height, h1.2, zero_div]
  have h5 : 0 ≤ height w cut' y (σ b) := (Q.isPlace hy).nonneg' _
  rw [h3, h, h] at h5
  rw [h4] at h2
  exact le_of_mul_le_mul_left (by linarith) (P.coord_corner_pos hbd).2

end Height

variable {M : Type*} [TopologicalSpace M] (S : IdealTriangulation M)
  {cut : S.Tet → Fin 4 → E3 →ᵃ[ℝ] ℝ} (hcut : ∀ t, IsCut (S.vertex t) (cut t))
  (hP : ∀ t, S.piece t = solid (S.vertex t) (cut t))
include hcut hP

/-- The gluings respect the distances from the cutting planes. -/
theorem height_glue (i : S.Pair) {σ : Equiv.Perm (Fin 4)} (hσ : σ (S.first i).2 = (S.second i).2)
    (h : ∀ (x : hexagon S.vertex S.piece (S.first i)) (b : Fin 4),
      (S.vertex (S.second i).1).coord (σ b) (S.glue i x) = (S.vertex (S.first i).1).coord b x)
    (x : hexagon S.vertex S.piece (S.first i)) {b : Fin 4} (hb : b ≠ (S.first i).2) :
    height (S.vertex (S.second i).1) (cut (S.second i).1) (S.glue i x) (σ b) =
      height (S.vertex (S.first i).1) (cut (S.first i).1) x b := by
  rw [height_eq_sum, height_eq_sum (x : E3), ← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [h]
  rcases eq_or_ne d (S.first i).2 with rfl | hd
  · rw [show (S.vertex (S.first i).1).coord (S.first i).2 x = 0 from x.2.2, zero_mul, zero_mul]
  rcases eq_or_ne b d with rfl | hbd
  · rw [height_self (hcut _), height_self (hcut _)]
  congr 1
  have hσ' : ∀ {c}, c ≠ (S.first i).2 → σ c ≠ (S.second i).2 := fun hc h1 =>
    hc (σ.injective (h1.trans hσ.symm))
  refine le_antisymm ?_ ?_
  · -- the corner of the second tetrahedron comes from a point of the first
    have h1 : corner (S.vertex (S.second i).1) (cut (S.second i).1) (σ b) (σ d) ∈
        hexagon S.vertex S.piece (S.second i) :=
      ⟨hP _ ▸ (hcut _).corner_mem_solid (σ.injective.ne hbd),
        (((hcut _).eq_corner_iff (σ.injective.ne hbd)).1 rfl).1 _ (hσ' hb).symm (hσ' hd).symm⟩
    have h2 := height_vertex_le (hcut (S.second i).1) (hcut (S.first i).1) σ.symm
      (σ.injective.ne hbd) (y := (S.glue i).symm ⟨_, h1⟩)
      ((hP _).subset ((S.glue i).symm ⟨_, h1⟩).2.1) fun e => by
        rw [← h, σ.apply_symm_apply, Homeomorph.apply_symm_apply]
    rwa [σ.symm_apply_apply, σ.symm_apply_apply] at h2
  · have h1 : corner (S.vertex (S.first i).1) (cut (S.first i).1) b d ∈
        hexagon S.vertex S.piece (S.first i) :=
      ⟨hP _ ▸ (hcut _).corner_mem_solid hbd,
        (((hcut _).eq_corner_iff hbd).1 rfl).1 _ hb.symm hd.symm⟩
    exact height_vertex_le (hcut _) (hcut _) σ hbd (y := S.glue i ⟨_, h1⟩)
      ((hP _).subset (S.glue i ⟨_, h1⟩).2.1) fun e => h ⟨_, h1⟩ e

/-- **The library's form of an ideal triangulation.**  The tetrahedra of `S` are those of a
triangulation of `M` by glued tetrahedra with all vertices truncated.  Corresponding points lie on
the same hexagons and on the same triangles. -/
theorem exists_gluedTetrahedra :
    ∃ (T : GluedTetrahedra M) (e : S.Tet ≃ T.Tet)
      (φ : ∀ t, S.piece t ≃ truncatedTetrahedron (T.ideal (e t))), (∀ t a, T.ideal t a) ∧
        ∀ t x, T.homeo (Quot.mk _ ⟨e t, φ t x⟩) = S.proj ⟨t, x⟩ ∧
          ∀ a, ((φ t x : Fin 4 → ℝ) a = 0 ↔ (S.vertex t).coord a x = 0) ∧
            ((φ t x : Fin 4 → ℝ) a = 2 / 3 ↔ cut t a x = 0) := by
  classical
  have := S.finite_tet
  have : Finite (S.Pair ⊕ S.Pair) := Finite.of_injective _ S.bijective_face.1
  have : Finite S.Pair := Finite.of_injective (Sum.inl : S.Pair → S.Pair ⊕ S.Pair) Sum.inl_injective
  choose σ hσ hσx using exists_perm_coord_glue S
  choose e s hs hes using fun t => (hcut t).exists_homeomorph_standardPiece
  let I : Fin 4 → Prop := fun _ => True
  let φ (t : S.Tet) : S.piece t ≃ₜ truncatedTetrahedron I :=
    ((Homeomorph.setCongr (hP t)).trans (e t)).trans
      (truncatedHomeomorph (S.vertex t) (I := I) fun _ => trivial).symm
  have hmem (t : S.Tet) (x : S.piece t) : (x : E3) ∈ solid (S.vertex t) (cut t) := hP t ▸ x.2
  have hφ (t : S.Tet) (x : S.piece t) : (φ t x : Fin 4 → ℝ) =
      rescale (bary (S.vertex t) x) (height (S.vertex t) (cut t) x) (s t ⟨x, hmem t x⟩) :=
    hes t ⟨x, hmem t x⟩
  have hsum (t : S.Tet) (x : S.piece t) : ∑ b, rescale (bary (S.vertex t) x)
      (height (S.vertex t) (cut t) x) (s t ⟨x, hmem t x⟩) b = 1 :=
    hφ t x ▸ (φ t x).2.1.2
  have hzero (t : S.Tet) (x : S.piece t) (a : Fin 4) :
      (φ t x : Fin 4 → ℝ) a = 0 ↔ (S.vertex t).coord a x = 0 := by
    rw [hφ]
    exact ((hcut t).isPlace (hmem t x)).rescale_eq_zero_iff (hs _ _)
  have htwo (t : S.Tet) (x : S.piece t) (a : Fin 4) :
      (φ t x : Fin 4 → ℝ) a = 2 / 3 ↔ cut t a x = 0 := by
    rw [hφ, ((hcut t).isPlace (hmem t x)).rescale_eq_iff (hs _ _), height, div_eq_zero_iff,
      or_iff_left (neg_pos.2 ((hcut t).1 a)).ne']
  -- corresponding points of two glued hexagons have the same rescaled coordinates
  have hglue (i : S.Pair) (x : hexagon S.vertex S.piece (S.first i)) (b : Fin 4) :
      (φ _ ⟨S.glue i x, (S.glue i x).2.1⟩ : Fin 4 → ℝ) (σ i b) =
        (φ _ ⟨x, x.2.1⟩ : Fin 4 → ℝ) b := by
    have h1 : ∀ r b, rescale (bary (S.vertex (S.second i).1) (S.glue i x))
        (height (S.vertex (S.second i).1) (cut (S.second i).1) (S.glue i x)) r (σ i b) =
          rescale (bary (S.vertex (S.first i).1) x)
            (height (S.vertex (S.first i).1) (cut (S.first i).1) x) r b := fun r b => by
      have h2 : bary (S.vertex (S.second i).1) (S.glue i x) (σ i b) =
        bary (S.vertex (S.first i).1) x b := hσx i x b
      rw [rescale, rescale, h2]
      rcases eq_or_ne b (S.first i).2 with rfl | hb
      · rw [show bary (S.vertex (S.first i).1) x (S.first i).2 = 0 from x.2.2, mul_zero, zero_div,
          zero_div]
      · rw [height_glue S hcut hP i (hσ i) (hσx i) x hb]
    rw [hφ, hφ, h1]
    congr 1
    refine ((hcut _).isPlace (hmem _ ⟨x, x.2.1⟩)).eq_of_sum_eq (hs _ _) (hs _ _) ?_
      (hsum _ ⟨x, x.2.1⟩)
    simp only [← h1]
    exact (Equiv.sum_comp (σ i) _).trans (hsum _ ⟨S.glue i x, (S.glue i x).2.1⟩)
  let side : S.Pair × Bool ≃ S.Tet × Fin 4 := (Equiv.prodComm _ _).trans
    ((Equiv.boolProdEquivSum _).trans (Equiv.ofBijective _ S.bijective_face))
  let E : (Σ t, S.piece t) ≃ₜ Σ _ : S.Tet, truncatedTetrahedron I :=
    (IsHomeomorph.sigmaMap (Y := fun _ : S.Tet => truncatedTetrahedron I) Function.bijective_id
      fun t => (φ t).isHomeomorph).homeomorph _
  have hE : ∀ x y, Glued S.glue x y ↔ GlueStep side σ (fun _ => I) (E x) (E y) := by
    intro x y
    constructor
    · rintro ⟨i, u, rfl, rfl⟩
      refine ⟨i, rfl, (hzero _ ⟨u, u.2.1⟩ _).2 u.2.2, rfl, funext fun b => ?_⟩
      obtain ⟨b, rfl⟩ := (σ i).surjective b
      rw [Function.comp_apply, Equiv.symm_apply_apply]
      exact hglue i u b
    · obtain ⟨t, x⟩ := x
      obtain ⟨t', y⟩ := y
      rintro ⟨i, h1, h2, h3, h4⟩
      obtain rfl : t = (S.first i).1 := h1
      obtain rfl : t' = (S.second i).1 := h3
      let u : hexagon S.vertex S.piece (S.first i) := ⟨x, x.2, (hzero _ x _).1 h2⟩
      refine ⟨i, u, rfl, congrArg (Sigma.mk _) ((φ _).injective (Subtype.ext (funext fun b => ?_)))⟩
      obtain ⟨b, rfl⟩ := (σ i).surjective b
      refine (congrFun h4 _).trans ?_
      rw [Function.comp_apply, Equiv.symm_apply_apply]
      exact (hglue i u b).symm
  obtain ⟨h, hh⟩ := exists_homeomorph_of_isQuotientMap
    (f := fun z => (Quot.mk _ z : GluedSpace side σ fun _ => I)) (g := fun z => S.proj (E.symm z))
    isQuotientMap_quot_mk (S.isQuotientMap_proj.comp E.symm.isQuotientMap) fun z z' => by
      obtain ⟨x, rfl⟩ := E.surjective z
      obtain ⟨y, rfl⟩ := E.surjective z'
      rw [E.symm_apply_apply, E.symm_apply_apply, S.proj_eq_proj_iff, ← Quot.eq]
      exact (Quot.congr E.toEquiv hE).apply_eq_iff_eq (x := Quot.mk _ x) (y := Quot.mk _ y)
  exact ⟨{
    Tet := S.Tet
    Face := S.Pair
    fintypeTet := Fintype.ofFinite _
    fintypeFace := Fintype.ofFinite _
    side := side
    perm := σ
    perm_apex := hσ
    ideal := fun _ => I
    ideal_perm := fun _ _ _ => Iff.rfl
    homeo := h }, Equiv.refl _, fun t => (φ t).toEquiv, fun _ _ => trivial, fun t x =>
      ⟨(hh (E ⟨t, x⟩)).trans (congrArg S.proj (E.symm_apply_apply _)), fun a =>
        ⟨hzero t x a, htwo t x a⟩⟩⟩

end ComparisonTheorems.IdealTriangulation.EuclideanSanity
