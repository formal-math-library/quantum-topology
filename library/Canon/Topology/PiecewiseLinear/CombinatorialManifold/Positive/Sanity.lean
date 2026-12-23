/-
Tests of positive cubes and orientation-preserving PL homeomorphisms.
-/
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Positive
import Canon.Lemmas.Topology.PiecewiseLinear.CubeEmbedding
import Canon.Lemmas.SimplicialComplex.LinearBijOn
import Canon.Lemmas.Topology.PiecewiseLinear.SignedVolumeLaws
import Canon.Lemmas.Topology.PiecewiseLinear.DiscKind
import Canon.Lemmas.FurtherTheory.PositiveCube.BentTriangle

/-!
# Sanity tests for `IsPositiveCube` and `IsPreservedBy`

For the orientation of a finite complex in `ℝⁿ` by determinants a cube inside it is positive when
it multiplies determinants by a positive number and is not when the number is negative; rotations,
swaps and reflections are instances.  Signed volumes are unique and change sign with the
orientation, so no cube is positive for an orientation and for its reverse, and neither for a map
of complexes.  Orientation-preserving homeomorphisms compose and can be inverted.  On complexes
whose faces all lie in `n`-simplices both notions are the classical ones, and a cube or a map
leaving the `n`-simplices is never positive or preserving.  In a triangle of the plane a square
bent along a line is positive, though no affine map agrees with it and some triangles that cross
the line change their orientation; a cube composed with an affine reflection is positive for the
reversed orientation.
-/

namespace PositiveSanity

open Set Geometry Geometry.SimplicialComplex Orientation

/-- A translated cube in a finite complex of `ℝⁿ` is positive. -/
theorem isPositiveCube_translate {n : ℕ} (K : SimplicialComplex ℝ (Fin n → ℝ))
    (hK : K.faces.Finite) (x : Fin n → ℝ) (h : (fun p => x + p) '' Icc (-1) 1 ⊆ K.space) :
    (euclideanOrientation K).IsPositiveCube fun p => x + p :=
  isPositiveCube_of_rowsDet hK (isPLEmbeddingOn_translate x) h zero_le_one fun p => by
    simpa using rowsDet_homothety x 1 p

/-- The identity preserves the orientation. -/
theorem isPreservedBy_id {n : ℕ} (K : SimplicialComplex ℝ (Fin n → ℝ)) (hK : K.faces.Finite) :
    (euclideanOrientation K).IsPreservedBy (euclideanOrientation K) (idEquiv K hK) :=
  isPreservedBy_of_forall_eq _ fun _ => rfl

theorem isPositiveCube_segment : (euclideanOrientation centredSegment).IsPositiveCube fun p => 0 + p :=
  isPositiveCube_translate _ finite_faces_centredSegment 0 fun _ ⟨p, hp, h⟩ => segment_subset_centredSegment (by simpa [← h] using hp)

theorem isPreservedBy_segment :
    (euclideanOrientation centredSegment).IsPreservedBy (euclideanOrientation centredSegment)
      (idEquiv centredSegment finite_faces_centredSegment) :=
  isPreservedBy_id _ _

/-- The reflection is not positive. -/
theorem not_isPositiveCube_reflection :
    ¬(euclideanOrientation centredSegment).IsPositiveCube fun p => -p := by
  rintro ⟨-, -, h⟩
  have hend : ∀ i, segmentEnds i ∈ Icc (-1 : Fin 1 → ℝ) 1 := fun i => by
    fin_cases i <;> simp [segmentEnds, Pi.le_def]
  have := h segmentEnds (-1) hend (fun w _ => by simp [Finset.sum_neg_distrib])
    ⟨segmentEnds, !![0, 1; 1, 0], isOrderedFace_segmentEnds,
      fun i j => by fin_cases i <;> fin_cases j <;> simp,
      fun i => by fin_cases i <;> simp,
      fun i => by fin_cases i <;> simp [segmentEnds],
      by simp [toFun_segmentEnds, Matrix.det_fin_two]⟩
  rw [show standardVolume segmentEnds = rowsDet segmentEnds from rfl, rowsDet_segmentEnds] at this
  linarith

/-- A cube outside the complex is not positive. -/
theorem not_isPositiveCube_outside :
    ¬(euclideanOrientation centredSegment).IsPositiveCube fun p => 5 + p := by
  rintro ⟨-, h, -⟩
  have := simplexUnion_subset_space
    ((exists_cover_iff finite_faces_centredSegment _).1 h ⟨0, ⟨fun _ => by simp, fun _ => by simp⟩, rfl⟩)
  rw [centredSegment, space_edgeComplex] at this
  obtain ⟨a, b, ha, hb, hab, he⟩ := this
  have := congrFun he 0
  simp [segmentEnds] at this
  linarith

/-- A constant map is not positive. -/
theorem not_isPositiveCube_constant :
    ¬(euclideanOrientation centredSegment).IsPositiveCube fun _ => 0 := by
  rintro ⟨h, -, -⟩
  have := h.1 (show (0 : Fin 1 → ℝ) ∈ Icc (-1) 1 from ⟨fun _ => by simp, fun _ => by simp⟩)
    (show (1 : Fin 1 → ℝ) ∈ Icc (-1) 1 from ⟨fun _ => by simp, le_rfl⟩) rfl
  simpa using congrFun this 0

/-- The identity does not carry an orientation to the opposite one. -/
theorem not_isPreservedBy_reverse :
    ¬(euclideanOrientation centredSegment).IsPreservedBy (euclideanOrientation centredSegment).reverse
      (idEquiv centredSegment finite_faces_centredSegment) := by
  intro h
  have hend : ∀ i, segmentEnds i ∈ centredSegment.space := fun i =>
    segment_subset_centredSegment (by fin_cases i <;> simp [segmentEnds, Pi.le_def])
  have hsame : ∀ (ω : centredSegment.Orientation 1) (v : ℝ), (ω.toFun segmentEnds : ℝ) = v →
      ω.HasSignedVolume segmentEnds v := fun ω v hv =>
    ⟨segmentEnds, !![1, 0; 0, 1], isOrderedFace_segmentEnds,
      fun i j => by fin_cases i <;> fin_cases j <;> simp,
      fun i => by fin_cases i <;> simp, fun i => by fin_cases i <;> simp [segmentEnds],
      by simp [hv, Matrix.det_fin_two]⟩
  have := h.2 (fun i => ⟨segmentEnds i, hend i⟩) 1 (-1) (fun w _ x hx => hx)
    (hsame _ 1 (by simp [toFun_segmentEnds]))
    (hsame _ (-1) (by simp [Orientation.reverse, toFun_segmentEnds]))
  linarith

theorem cons_one_eq (x : Fin 2 → ℝ) : (Fin.cons 1 x : Fin 3 → ℝ) = ![1, x 0, x 1] := by
  funext l; fin_cases l <;> rfl

theorem range_vertex {E : Type*} (u : Fin (0 + 1) → E) : range u = {u 0} := by
  ext x
  refine ⟨?_, fun h => ⟨0, h.symm⟩⟩
  rintro ⟨i, rfl⟩
  rw [Fin.ext (by omega) (a := i) (b := 0)]
  rfl

/-- A quarter turn of the square, scaled and moved, is positive. -/
theorem isPositiveCube_turn (K : SimplicialComplex ℝ (Fin 2 → ℝ)) (hK : K.faces.Finite)
    (hsq : Icc (-3 : Fin 2 → ℝ) 3 ⊆ K.space) :
    (euclideanOrientation K).IsPositiveCube fun p => ![1 - 2 * p 1, 1 + 2 * p 0] := by
  let A : (Fin 2 → ℝ) →ᵃ[ℝ] (Fin 2 → ℝ) :=
    AffineMap.const ℝ _ ![1, 1] + (LinearMap.pi ![(-2 : ℝ) • LinearMap.proj 1,
      (2 : ℝ) • LinearMap.proj 0]).toAffineMap
  have hA : (fun p : Fin 2 → ℝ => ![1 - 2 * p 1, 1 + 2 * p 0]) = A := by
    funext p i
    fin_cases i <;> simp [A, sub_eq_add_neg, add_comm]
  refine isPositiveCube_of_rowsDet hK ?_ ?_ (r := 4) (by norm_num) fun p => ?_
  · rw [hA]
    refine isPLEmbeddingOn_affine (isCompactPolyhedron_Icc _ _) A fun x _ y _ h => ?_
    rw [← hA] at h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp at h0 h1
    funext i
    fin_cases i <;> simp [h0, h1]
  · rintro _ ⟨p, hp, rfl⟩
    refine hsq ⟨fun i => ?_, fun i => ?_⟩ <;>
      · have h0 := hp.1 0; have h1 := hp.2 0; have h2 := hp.1 1; have h3 := hp.2 1
        fin_cases i <;> simp at * <;> linarith
  · simp [rowsDet, Matrix.det_fin_three, cons_one_eq]
    ring

/-- Exchanging the two coordinates of a square turns the orientation round. -/
theorem not_isPositiveCube_swap (K : SimplicialComplex ℝ (Fin 2 → ℝ)) :
    ¬(euclideanOrientation K).IsPositiveCube fun p => ![p 1, p 0] :=
  not_isPositiveCube_of_rowsDet (r := -1) (by norm_num) fun p => by
    simp [rowsDet, Matrix.det_fin_three, cons_one_eq]
    ring

section Laws

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [DecidableEq E] [DecidableEq F]
  [DecidableEq G] {n : ℕ} {K : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ F}
  {M : SimplicialComplex ℝ G} {ω : K.Orientation n} {ω' : L.Orientation n} {ω'' : M.Orientation n}

/-- The signed volume of `n + 1` points is a single number. -/
theorem hasSignedVolume_unique {p : Fin (n + 1) → E} {c c' : ℝ} (h : ω.HasSignedVolume p c)
    (h' : ω.HasSignedVolume p c') : c = c' :=
  h.unique h'

/-- No cube is positive for an orientation and for its reverse. -/
theorem not_isPositiveCube_both {g : (Fin n → ℝ) → E} :
    ¬(ω.IsPositiveCube g ∧ ω.reverse.IsPositiveCube g) :=
  fun h => h.1.not_reverse h.2

/-- Composites of orientation-preserving homeomorphisms preserve orientation. -/
theorem isPreservedBy_trans {e : PLEquiv K L} {f : PLEquiv L M} (h : ω.IsPreservedBy ω' e)
    (h' : ω'.IsPreservedBy ω'' f) : ω.IsPreservedBy ω'' (e.trans f) :=
  h.trans h'

/-- Inverses of orientation-preserving homeomorphisms preserve orientation. -/
theorem isPreservedBy_symm {e : PLEquiv K L} (h : ω.IsPreservedBy ω' e) :
    ω'.IsPreservedBy ω e.symm :=
  h.symm

/-- An orientation is preserved by the identity, whatever the complex. -/
theorem isPreservedBy_refl (e : PLEquiv K K) (he : ∀ x, e.toEquiv x = x) :
    ω.IsPreservedBy ω e :=
  isPreservedBy_of_forall_eq e he

/-- A homeomorphism does not carry an orientation both to an orientation and to its reverse. -/
theorem not_isPreservedBy_both {e : PLEquiv K L} (hK : ∃ u : Fin (n + 1) → E, K.IsOrderedFace u) :
    ¬(ω.IsPreservedBy ω' e ∧ ω.IsPreservedBy ω'.reverse e) :=
  fun h => h.1.not_reverse hK h.2

/-- A finite complex whose faces all lie in `n`-simplices gives back the classical notion of a
positive cube: a PL embedding in the polyhedron with volumes of the same sign. -/
theorem isPositiveCube_iff_of_pure (hK : K.faces.Finite)
    (h : ∀ s ∈ K.faces, ∃ u : Fin (n + 1) → E, K.IsOrderedFace u ∧ (s : Set E) ⊆ range u)
    {g : (Fin n → ℝ) → E} :
    ω.IsPositiveCube g ↔ IsPLEmbeddingOn (Icc (-1) 1) g ∧ g '' Icc (-1) 1 ⊆ K.space ∧
      ∀ (p : Fin (n + 1) → Fin n → ℝ) (c : ℝ), (∀ i, p i ∈ Icc (-1) 1) →
        (∀ w ∈ _root_.stdSimplex ℝ (Fin (n + 1)), g (∑ i, w i • p i) = ∑ i, w i • g (p i)) →
          ω.HasSignedVolume (fun i => g (p i)) c → 0 ≤ standardVolume p * c := by
  refine and_congr_right fun _ => and_congr_left fun _ => ?_
  rw [exists_cover_iff hK, simplexUnion_eq_space h]

/-- For two complexes whose faces all lie in `n`-simplices preservation is the classical condition
on signs alone. -/
theorem isPreservedBy_iff_of_pure
    (hK : ∀ s ∈ K.faces, ∃ u : Fin (n + 1) → E, K.IsOrderedFace u ∧ (s : Set E) ⊆ range u)
    (hL : ∀ s ∈ L.faces, ∃ u : Fin (n + 1) → F, L.IsOrderedFace u ∧ (s : Set F) ⊆ range u)
    {e : PLEquiv K L} :
    ω.IsPreservedBy ω' e ↔ ∀ (p : Fin (n + 1) → K.space) (c c' : ℝ),
      (∀ w ∈ _root_.stdSimplex ℝ (Fin (n + 1)), ∀ x : K.space,
        (x : E) = ∑ i, w i • (p i : E) → (e.toEquiv x : F) = ∑ i, w i • (e.toEquiv (p i) : F)) →
        ω.HasSignedVolume (fun i => (p i : E)) c →
          ω'.HasSignedVolume (fun i => (e.toEquiv (p i) : F)) c' → 0 ≤ c * c' :=
  and_iff_right fun x => by
    rw [simplexUnion_eq_space hK, simplexUnion_eq_space hL]
    exact iff_of_true x.2 (e.toEquiv x).2

end Laws

/-- The segment with its two ends is such a complex. -/
theorem pure_centredSegment : ∀ s ∈ centredSegment.faces,
    ∃ u : Fin 2 → Fin 1 → ℝ, centredSegment.IsOrderedFace u ∧ (s : Set (Fin 1 → ℝ)) ⊆ range u :=
  fun _ hs => ⟨segmentEnds, isOrderedFace_segmentEnds, fun x hx => by
    have := hs.2 hx
    simp only [segmentEnds, Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩]⟩

theorem neg_bijOn_centredSegment : BijOn (fun p => -p) centredSegment.space centredSegment.space := by
  have h : ∀ p ∈ centredSegment.space, -p ∈ centredSegment.space := fun p hp => by
    rw [centredSegment, space_edgeComplex] at hp
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hp
    rw [centredSegment, space_edgeComplex]
    refine ⟨b, a, hb, ha, by linarith, ?_⟩
    funext i
    rw [Fin.eq_zero i]
    simp [segmentEnds]
  exact ⟨h, neg_injective.injOn, fun p hp => ⟨-p, h p hp, neg_neg p⟩⟩

/-- The reflection of the segment, as a PL homeomorphism. -/
noncomputable def reflection : PLEquiv centredSegment centredSegment :=
  PLEquiv.ofLinearBijOn finite_faces_centredSegment finite_faces_centredSegment (-LinearMap.id)
    neg_bijOn_centredSegment

/-- The reflection of the segment carries the orientation to the opposite one. -/
theorem isPreservedBy_reflection_reverse :
    (euclideanOrientation centredSegment).IsPreservedBy (euclideanOrientation centredSegment).reverse
      reflection := by
  refine (isPreservedBy_iff_of_pure pure_centredSegment pure_centredSegment).2
    fun p c c' _ hc hc' => ?_
  obtain ⟨u, A, hu, -, hA, hp, rfl⟩ := hc
  obtain ⟨u', A', hu', -, hA', hp', hc'⟩ := hasSignedVolume_reverse.1 hc'
  have e1 := rowsDet_combination u _ A hA hp
  have e2 := rowsDet_combination u' _ A' hA' hp'
  have e3 : rowsDet (fun i => (reflection.toEquiv (p i) : Fin 1 → ℝ)) =
      -rowsDet (fun i => (p i : Fin 1 → ℝ)) := by
    have e : ∀ i, (reflection.toEquiv (p i) : Fin 1 → ℝ) = -(p i : Fin 1 → ℝ) := fun i => rfl
    simp only [e]
    simpa [neg_smul] using rowsDet_homothety 0 (-1) fun i => (p i : Fin 1 → ℝ)
  rw [e3, e1] at e2
  have hpos := mul_pos (euclideanOrientation_apply hu) (euclideanOrientation_apply hu')
  refine nonneg_of_mul_nonneg_left ?_ hpos
  rw [show c' = -(((euclideanOrientation centredSegment).toFun u' : ℝ) * A'.det) by linarith,
    show ((euclideanOrientation centredSegment).toFun u : ℝ) * A.det *
      -(((euclideanOrientation centredSegment).toFun u' : ℝ) * A'.det) *
      (((euclideanOrientation centredSegment).toFun u : ℝ) * rowsDet u *
        (((euclideanOrientation centredSegment).toFun u' : ℝ) * rowsDet u')) =
      (((euclideanOrientation centredSegment).toFun u : ℝ) *
        ((euclideanOrientation centredSegment).toFun u' : ℝ) * (A.det * rowsDet u)) ^ 2 by
      linear_combination (((euclideanOrientation centredSegment).toFun u : ℝ) ^ 2 *
        ((euclideanOrientation centredSegment).toFun u' : ℝ) ^ 2 * (A.det * rowsDet u)) * e2]
  exact sq_nonneg _

/-- The reflection of the segment does not preserve its orientation. -/
theorem not_isPreservedBy_reflection :
    ¬(euclideanOrientation centredSegment).IsPreservedBy (euclideanOrientation centredSegment)
      reflection :=
  fun h => h.not_reverse ⟨segmentEnds, isOrderedFace_segmentEnds⟩ isPreservedBy_reflection_reverse

/-- A cube of dimension zero inside the segment, away from its vertices, is not positive for any
orientation of the vertices. -/
theorem not_isPositiveCube_inside :
    ∀ ω : centredSegment.Orientation 0, ¬ω.IsPositiveCube fun _ => 0 := by
  rintro ω ⟨-, hS, -⟩
  obtain ⟨u, hu, h0⟩ := (exists_cover_iff finite_faces_centredSegment _).1 hS
    (mem_image_of_mem _ (show (0 : Fin 0 → ℝ) ∈ Icc (-1 : Fin 0 → ℝ) 1 from
      ⟨fun i => i.elim0, fun i => i.elim0⟩))
  rw [range_vertex, convexHull_singleton, mem_singleton_iff] at h0
  have hu' := hu.2.2 (Finset.mem_image_of_mem u (Finset.mem_univ 0))
  simp only [segmentEnds, Finset.mem_insert, Finset.mem_singleton] at hu'
  rcases hu' with h | h <;> rw [← h0] at h <;> simpa using congrFun h 0

/-- The identity from a subdivided segment to the segment preserves no orientations of vertices:
the new vertex does not go to a vertex. -/
theorem not_isPreservedBy_subdivision :
    ∀ (T : SimplicialComplex ℝ (Fin 1 → ℝ)) (e : PLEquiv T centredSegment)
      (ω : T.Orientation 0) (ω' : centredSegment.Orientation 0),
      ({0} : Finset (Fin 1 → ℝ)) ∈ T.faces → (∀ x, (e.toEquiv x : Fin 1 → ℝ) = x) →
        ¬ω.IsPreservedBy ω' e := by
  intro T e ω ω' h0 he h
  have hu : T.IsOrderedFace fun _ : Fin 1 => (0 : Fin 1 → ℝ) :=
    ⟨fun a b _ => Fin.ext (by omega), by simpa using h0⟩
  have hmem : (0 : Fin 1 → ℝ) ∈ T.space :=
    T.convexHull_subset_space h0 (subset_convexHull ℝ _ (by simp))
  obtain ⟨u, hu', hx⟩ := (h.1 ⟨0, hmem⟩).1 ⟨_, hu, subset_convexHull ℝ _ ⟨0, rfl⟩⟩
  rw [he, range_vertex, convexHull_singleton, mem_singleton_iff] at hx
  have hv := hu'.2.2 (Finset.mem_image_of_mem u (Finset.mem_univ 0))
  simp only [segmentEnds, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with e' | e' <;> rw [← hx] at e' <;> simpa using congrFun e' 0

section Bent

open FurtherTheory.PositiveCube

/-- In `ℝⁿ` an embedded cube is positive when it keeps the sign of the determinant of the points
on whose convex hull it is affine. -/
theorem isPositiveCube_of_pieces {n : ℕ} {K : SimplicialComplex ℝ (Fin n → ℝ)}
    (hK : K.faces.Finite) {g : (Fin n → ℝ) → Fin n → ℝ} (hg : IsPLEmbeddingOn (Icc (-1) 1) g)
    (h : g '' Icc (-1) 1 ⊆ K.space)
    (hdet : ∀ p : Fin (n + 1) → Fin n → ℝ,
      (∀ w ∈ _root_.stdSimplex ℝ (Fin (n + 1)), g (∑ i, w i • p i) = ∑ i, w i • g (p i)) →
        0 ≤ rowsDet p * rowsDet fun i => g (p i)) :
    (euclideanOrientation K).IsPositiveCube g := by
  refine ⟨hg, (exists_cover_iff hK _).2 (image_cube_subset_simplexUnion hK hg h),
    fun p c _ haff hc => ?_⟩
  obtain ⟨u, M, hu, -, h1, hp, rfl⟩ := hc
  have e := rowsDet_combination u _ M h1 hp
  have hpos := euclideanOrientation_apply hu
  refine nonneg_of_mul_nonneg_left ?_ hpos
  rw [show Orientation.standardVolume p = rowsDet p from rfl,
    show rowsDet p * (((euclideanOrientation K).toFun u : ℝ) * M.det) *
      (((euclideanOrientation K).toFun u : ℝ) * rowsDet u) =
      ((euclideanOrientation K).toFun u : ℝ) ^ 2 * (rowsDet p * rowsDet fun i => g (p i)) by
      rw [e]; ring]
  exact mul_nonneg (sq_nonneg _) (hdet p haff)

/-- A positive cube after an affine reflection of the cube is positive for the reversed
orientation. -/
theorem isPositiveCube_comp_reflection {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [DecidableEq E] {K : SimplicialComplex ℝ E} {ω : K.Orientation n}
    {g : (Fin n → ℝ) → E} (hg : ω.IsPositiveCube g) (L : (Fin n → ℝ) →ᵃ[ℝ] Fin n → ℝ)
    (hL : MapsTo L (Icc (-1) 1) (Icc (-1) 1)) (hinj : InjOn L (Icc (-1) 1)) {r : ℝ} (hr : r < 0)
    (hdet : ∀ p : Fin (n + 1) → Fin n → ℝ, rowsDet (fun i => L (p i)) = r * rowsDet p) :
    ω.reverse.IsPositiveCube (g ∘ L) := by
  obtain ⟨hPL, ⟨S, hS, hsub⟩, hsgn⟩ := hg
  refine ⟨hPL.comp (isPLEmbeddingOn_affine (isCompactPolyhedron_Icc _ _) L hinj) hL,
    ⟨S, hS, (image_comp g L _).trans_subset ((image_mono hL.image_subset).trans hsub)⟩,
    fun p c hp haff hc => ?_⟩
  have h := hsgn (fun i => L (p i)) (-c) (fun i => hL (hp i)) (fun w hw => ?_)
    (hasSignedVolume_reverse.1 hc)
  · rw [show Orientation.standardVolume (fun i => L (p i)) = rowsDet fun i => L (p i) from rfl,
      hdet] at h
    refine nonneg_of_mul_nonneg_right (a := -r) ?_ (neg_pos.2 hr)
    rw [show Orientation.standardVolume p = rowsDet p from rfl]
    linarith
  · have e : L (∑ i, w i • p i) = ∑ i, w i • L (p i) := by
      rw [← Finset.affineCombination_eq_linear_combination _ _ _ hw.2,
        Finset.map_affineCombination _ _ _ hw.2,
        Finset.affineCombination_eq_linear_combination _ _ _ hw.2]
      rfl
    rw [← e]
    exact haff w hw

/-- The reflected segment is positive for the reversed orientation. -/
theorem isPositiveCube_reflection_reverse :
    (euclideanOrientation centredSegment).reverse.IsPositiveCube fun p => -p := by
  have h := isPositiveCube_comp_reflection isPositiveCube_segment
    (-LinearMap.id : (Fin 1 → ℝ) →ₗ[ℝ] Fin 1 → ℝ).toAffineMap
    (fun p hp => ⟨by simpa using neg_le_neg hp.2, by simpa using neg_le_neg hp.1⟩)
    (fun p _ q _ e => neg_injective e) (r := -1) (by norm_num)
    fun p => by simpa [neg_smul] using rowsDet_homothety 0 (-1) p
  convert h using 1
  funext p
  simp

/-- The square bent along a line is positive in the triangle. -/
theorem isPositiveCube_bentShear :
    (euclideanOrientation triangle).IsPositiveCube bentShear :=
  isPositiveCube_of_pieces finite_faces_triangle isPLEmbeddingOn_bentShear
    (image_subset_iff.2 fun _ hp => bentShear_mem_triangle hp)
    fun p hp => by rw [rowsDet_bentShear hp]; exact mul_self_nonneg _

/-- The exchange of the two coordinates. -/
def exchange : (Fin 2 → ℝ) →ᵃ[ℝ] Fin 2 → ℝ :=
  (LinearMap.pi ![LinearMap.proj 1, LinearMap.proj 0]).toAffineMap

/-- The bent square with its coordinates exchanged is positive for the reversed orientation. -/
theorem isPositiveCube_bentShear_reverse :
    (euclideanOrientation triangle).reverse.IsPositiveCube (bentShear ∘ exchange) := by
  have he : ∀ p, exchange p = ![p 1, p 0] := fun p => by
    funext l; fin_cases l <;> simp [exchange]
  refine isPositiveCube_comp_reflection isPositiveCube_bentShear exchange (fun p hp => ?_)
    (fun p _ q _ h => ?_) (r := -1) (by norm_num) fun p => ?_
  · rw [he]
    constructor <;> intro l <;> fin_cases l
    exacts [hp.1 1, hp.1 0, hp.2 1, hp.2 0]
  · rw [he, he] at h
    funext l
    fin_cases l
    exacts [by simpa using congrFun h 1, by simpa using congrFun h 0]
  · simp [rowsDet_plane, he, mul_comm]

/-- The bent square with its coordinates exchanged is not positive. -/
theorem not_isPositiveCube_bentShear_exchange :
    ¬(euclideanOrientation triangle).IsPositiveCube (bentShear ∘ exchange) :=
  fun h => h.not_reverse isPositiveCube_bentShear_reverse

/-- A turned and scaled square is positive in the triangle. -/
theorem isPositiveCube_turn_triangle :
    (euclideanOrientation triangle).IsPositiveCube fun p => ![1 - 2 * p 1, 1 + 2 * p 0] :=
  isPositiveCube_turn _ finite_faces_triangle square_subset_triangle

/-- In a triangulated square the square itself is positive, though it lies in no one triangle. -/
theorem exists_isPositiveCube_square :
    ∃ K : SimplicialComplex ℝ (Fin 2 → ℝ), K.faces.Finite ∧ K.space = Icc (-1) 1 ∧
      (euclideanOrientation K).IsPositiveCube fun p => 0 + p := by
  obtain ⟨K, hK, hsp, -⟩ := exists_space_eq_Icc (-1 : Fin 2 → ℝ) 1 (L := ∅) finite_empty
  exact ⟨K, hK, hsp, isPositiveCube_translate K hK 0 (by simp [hsp])⟩

/-- Positivity is a property of the restriction of the map to the cube. -/
theorem isPositiveCube_congr {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq E] {K : SimplicialComplex ℝ E} {ω : K.Orientation n} {g g' : (Fin n → ℝ) → E}
    (hg : ω.IsPositiveCube g) (h : EqOn g g' (Icc (-1) 1)) : ω.IsPositiveCube g' := by
  obtain ⟨⟨hinj, T, hT, hPL⟩, ⟨S, hS, hsub⟩, hsgn⟩ := hg
  refine ⟨⟨hinj.congr h, T, hT, ?_⟩, ⟨S, hS, h.image_eq ▸ hsub⟩, fun p c hp haff hc => ?_⟩
  · convert hPL using 1
    funext x
    exact (h (hT ▸ x.2)).symm
  · have he : (fun i => g' (p i)) = fun i => g (p i) := funext fun i => (h (hp i)).symm
    refine hsgn p c hp (fun w hw => ?_) (he ▸ hc)
    rw [h ((convex_Icc _ _).sum_mem (fun i _ => hw.1 i) hw.2 fun i _ => hp i), haff w hw]
    simp only [fun i => h (hp i)]

/-- The identity of the segment extended by a contracted reflection outside it is positive. -/
theorem isPositiveCube_segment_extended :
    (euclideanOrientation centredSegment).IsPositiveCube
      fun p => if |p 0| ≤ 1 then p else -(1 / 4 : ℝ) • p :=
  isPositiveCube_congr isPositiveCube_segment fun p hp =>
    (zero_add p).trans (if_pos (abs_le.2 ⟨hp.1 0, hp.2 0⟩)).symm

/-- In `ℝⁿ` a PL homeomorphism that maps the `n`-simplices onto each other preserves orientation
when it keeps the sign of the determinant of the points on whose convex hull it is affine. -/
theorem isPreservedBy_of_pieces {n : ℕ} {K L : SimplicialComplex ℝ (Fin n → ℝ)} (e : PLEquiv K L)
    (hU : ∀ x : K.space, (x : Fin n → ℝ) ∈ simplexUnion K n ↔
      (e.toEquiv x : Fin n → ℝ) ∈ simplexUnion L n)
    (hdet : ∀ p : Fin (n + 1) → K.space,
      (∀ w ∈ _root_.stdSimplex ℝ (Fin (n + 1)), ∀ x : K.space,
        (x : Fin n → ℝ) = ∑ i, w i • (p i : Fin n → ℝ) →
          (e.toEquiv x : Fin n → ℝ) = ∑ i, w i • (e.toEquiv (p i) : Fin n → ℝ)) →
        0 ≤ rowsDet (fun i => (p i : Fin n → ℝ)) *
          rowsDet fun i => (e.toEquiv (p i) : Fin n → ℝ)) :
    (euclideanOrientation K).IsPreservedBy (euclideanOrientation L) e := by
  refine ⟨hU, fun p c c' haff hc hc' => ?_⟩
  obtain ⟨u, A, hu, -, hA, hp, rfl⟩ := hc
  obtain ⟨v, B, hv, -, hB, hq, rfl⟩ := hc'
  have e1 := rowsDet_combination u _ A hA hp
  have e2 := rowsDet_combination v _ B hB hq
  have hpos := mul_pos (euclideanOrientation_apply hu) (euclideanOrientation_apply hv)
  refine nonneg_of_mul_nonneg_left ?_ hpos
  have h := mul_nonneg (sq_nonneg (((euclideanOrientation K).toFun u : ℝ) *
    ((euclideanOrientation L).toFun v : ℝ))) (hdet p haff)
  rw [e1, e2] at h
  linarith

/-- The faces of the triangle lie in its one `2`-simplex. -/
theorem pure_triangle : ∀ s ∈ triangle.faces,
    ∃ u : Fin 3 → Fin 2 → ℝ, triangle.IsOrderedFace u ∧ (s : Set (Fin 2 → ℝ)) ⊆ range u :=
  fun _ hs => ⟨corners, isOrderedFace_corners, fun x hx => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (hs.2 hx)
    exact mem_range_self i⟩

/-- Example. A bent homeomorphism of a triangle preserves orientation, though three points on the
two sides of the bend go round the other way: only where it is affine are volumes compared. -/
theorem isPreservedBy_bend :
    (euclideanOrientation triangle).IsPreservedBy (euclideanOrientation triangle) bendEquiv := by
  refine isPreservedBy_of_pieces bendEquiv (fun x => ?_) fun p haff => ?_
  · rw [simplexUnion_eq_space pure_triangle]
    exact iff_of_true x.2 (bendEquiv.toEquiv x).2
  · refine rowsDet_bend fun i j => ?_
    have hw : Pi.single i (1 / 2 : ℝ) + Pi.single j (1 / 2) ∈ _root_.stdSimplex ℝ (Fin 3) := by
      refine ⟨fun k => add_nonneg ?_ ?_, ?_⟩
      · by_cases hk : k = i <;> simp [hk]
      · by_cases hk : k = j <;> simp [hk]
      · simp [Finset.sum_add_distrib]
        norm_num
    have key : ∀ f : Fin 3 → Fin 2 → ℝ,
        ∑ k, (Pi.single i (1 / 2 : ℝ) + Pi.single j (1 / 2) : Fin 3 → ℝ) k • f k =
          (1 / 2 : ℝ) • f i + (1 / 2 : ℝ) • f j := fun f => by
      simp [add_smul, Finset.sum_add_distrib, Pi.single_apply, ite_smul]
    have hm : (1 / 2 : ℝ) • (p i : Fin 2 → ℝ) + (1 / 2 : ℝ) • (p j : Fin 2 → ℝ) ∈ triangle.space := by
      obtain ⟨a0, a1, a2⟩ := mem_triangle_space.1 (p i).2
      obtain ⟨b0, b1, b2⟩ := mem_triangle_space.1 (p j).2
      rw [mem_triangle_space]
      simp
      refine ⟨?_, ?_, ?_⟩ <;> linarith
    exact (haff _ hw ⟨_, hm⟩ (key fun k => (p k : Fin 2 → ℝ)).symm).trans
      (key fun k => (bendEquiv.toEquiv (p k) : Fin 2 → ℝ))

/-- The three points have positive volume and their images negative. -/
theorem bend_turns_probe :
    0 < rowsDet bendProbe ∧
      rowsDet (fun i => (bendEquiv.toEquiv ⟨bendProbe i, bendProbe_mem i⟩ : Fin 2 → ℝ)) < 0 :=
  rowsDet_bendProbe

end Bent

end PositiveSanity
