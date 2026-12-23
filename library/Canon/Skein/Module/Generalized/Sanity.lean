import Canon.Skein.Module.Generalized
import Canon.Lemmas.Skein.PlaneDiscs

/-!
# Tests for the labelings of a surface

The labelings `SurfaceLabeling` of an oriented surface by finitely many disjoint discs with
labels, and the set `SurfaceLabeling.axis` swept by the horizontal axes of the discs.

* The disc: its orientation is the one of the plane (`discOrientation_preserves_val`,
  `eq_discOrientation_of_preserves_val`); a differentiable map of the plane preserves it at a
  point of the disc exactly when the determinant of its derivative is positive
  (`preservesAt_iff_det_pos`), and the reflection in the horizontal axis reverses it
  (`not_preserves_reflect`).
* Examples: unit discs about any finite family of points of the plane at mutual distance at least
  two (`ofCentres`), among them the source's two discs about `(0, 0)` and `(3, 0)` (`twoDiscs`,
  `exists_disjoint_discs`);
  the labeling without discs (`empty`); the reflected disc in the plane with its opposite
  orientation (`reflected`).
* What is not a labeling: the overlapping unit discs about `(0, 0)` and `(1, 0)`
  (`not_exists_overlapping`), the reflected disc (`not_exists_reflected`), a disc of a labeling
  for the opposite orientation (`disc_ne_disc_reverse`).
* Properties: the discs are injective immersions (`disc_injective`, `bijective_mfderiv_disc`);
  a point of a disc is sent to the set `axis` exactly when it lies on the horizontal axis
  (`disc_mem_axis_iff`); the values of `axis` on the examples (`axis_ofCentres`,
  `axis_twoDiscs`, `single_zero_mem_axis_twoDiscs_iff`, `axis_empty`).
-/

namespace SurfaceLabelingSanity

open Set Metric PlaneDiscs
open SurfaceLabeling (Disc discOrientation)
open scoped Manifold ContDiff

noncomputable section

/-! ### The disc and its orientation -/

/-- The open unit disc consists of the points of the plane of norm less than one. -/
theorem mem_disc_iff (p : EuclideanSpace ℝ (Fin 2)) : p ∈ Disc ↔ ‖p‖ < 1 := by
  change p ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ↔ ‖p‖ < 1
  rw [mem_ball, dist_zero_right]

/-- The orientation of the disc is that of the plane: the inclusion of the open unit disc into
the plane, with its standard orientation, preserves orientation. -/
theorem discOrientation_preserves_val :
    discOrientation.Preserves (Manifold.Orientation.euclidean 2)
      (Subtype.val : Disc → EuclideanSpace ℝ (Fin 2)) :=
  Manifold.Orientation.preserves_comap _ _ _ _

/-- The orientation of the disc is the only one for which the inclusion into the plane, with its
standard orientation, preserves orientation. -/
theorem eq_discOrientation_of_preserves_val (o' : Manifold.Orientation (𝓡 2) Disc)
    (h : o'.Preserves (Manifold.Orientation.euclidean 2)
      (Subtype.val : Disc → EuclideanSpace ℝ (Fin 2))) :
    o' = discOrientation :=
  Manifold.Orientation.eq_comap_of_preserves _ _ h

/-- **Positive determinant.** The restriction to the disc of a differentiable map `g` of the
plane preserves orientation at a point, from the disc to the plane with its standard
orientation, exactly when the determinant of the derivative of `g` there is positive. -/
theorem preservesAt_iff_det_pos {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (p : Disc) (hg : DifferentiableAt ℝ g p) :
    discOrientation.PreservesAt (Manifold.Orientation.euclidean 2) (fun q : Disc ↦ g q) p ↔
      0 < LinearMap.det
        (fderiv ℝ g p : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
  preservesAt_comp_val_iff Disc discOrientation discOrientation_preserves_val p hg

/-- The reflection of the disc in its horizontal axis does not preserve orientation. -/
theorem not_preserves_reflect :
    ¬ discOrientation.Preserves (Manifold.Orientation.euclidean 2) (reflect Disc) :=
  fun h ↦ not_preservesAt_reflect Disc discOrientation discOrientation_preserves_val
    ⟨0, (mem_disc_iff 0).2 (by simp)⟩ (h _)

/-! ### Examples -/

section Examples

variable {A : Type*}

/-- Unit discs in the plane about the points `c i`, any two of them at distance at least two,
with labels `V i`: a labeling of the plane. -/
def ofCentres {n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin 2))
    (hc : Pairwise fun i j ↦ 2 ≤ dist (c i) (c j)) (V : Fin n → A) :
    SurfaceLabeling (Manifold.Orientation.euclidean 2) A where
  n := n
  disc i := shift Disc (c i)
  contMDiff i := contMDiff_shift Disc (c i)
  isEmbedding i := isEmbedding_shift Disc (c i)
  isPreserving i := preserves_shift Disc discOrientation (c i) discOrientation_preserves_val
  pairwise_disjoint i j hij := by
    change Disjoint (range (shift Disc (c i))) (range (shift Disc (c j)))
    rw [range_shift_ball, range_shift_ball]
    exact ball_disjoint_ball (by norm_num; exact hc hij)
  label := V

/-- The image of the `i`-th disc of `ofCentres` is the open disc of radius one about `c i`. -/
theorem range_ofCentres_disc {n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin 2))
    (hc : Pairwise fun i j ↦ 2 ≤ dist (c i) (c j)) (V : Fin n → A) (i : Fin n) :
    range ((ofCentres c hc V).disc i) = ball (c i) 1 :=
  range_shift_ball (c i)

/-- The centres `(0, 0)` and `(3, 0)` of the two discs of the source's example. -/
def centres : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![0, EuclideanSpace.single 0 3]

theorem pairwise_centres : Pairwise fun i j ↦ 2 ≤ dist (centres i) (centres j) := by
  have h : ‖(EuclideanSpace.single 0 3 : EuclideanSpace ℝ (Fin 2))‖ = 3 := by simp
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · simp only [centres, Fin.zero_eta, Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one,
      dist_zero_left, h]
    norm_num
  · simp only [centres, Fin.zero_eta, Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one,
      dist_zero_right, h]
    norm_num
  · exact absurd rfl hij

/-- The source's example: the two unit discs in the plane about `(0, 0)` and `(3, 0)`, labelled
`V₁` and `V₂`. -/
def twoDiscs (V₁ V₂ : A) : SurfaceLabeling (Manifold.Orientation.euclidean 2) A :=
  ofCentres centres pairwise_centres ![V₁, V₂]

/-- The example has two discs: the open unit discs about `(0, 0)` and about `(3, 0)`, with the
labels `V₁` and `V₂`. -/
theorem twoDiscs_spec (V₁ V₂ : A) :
    (twoDiscs V₁ V₂).n = 2 ∧
      range ((twoDiscs V₁ V₂).disc (0 : Fin 2)) = ball 0 1 ∧
      range ((twoDiscs V₁ V₂).disc (1 : Fin 2)) = ball (EuclideanSpace.single 0 3) 1 ∧
      (twoDiscs V₁ V₂).label (0 : Fin 2) = V₁ ∧ (twoDiscs V₁ V₂).label (1 : Fin 2) = V₂ :=
  ⟨rfl, range_shift_ball _, range_shift_ball _, rfl, rfl⟩

/-- The source's example, as an existence statement: the plane has a labeling with two distinct
discs that are the unit discs about `(0, 0)` and `(3, 0)`, labelled `V₁` and `V₂`. -/
theorem exists_disjoint_discs (V₁ V₂ : A) :
    ∃ X : SurfaceLabeling (Manifold.Orientation.euclidean 2) A, ∃ i j, i ≠ j ∧
      X.disc i = shift Disc 0 ∧ X.disc j = shift Disc (EuclideanSpace.single 0 3) ∧
      X.label i = V₁ ∧ X.label j = V₂ :=
  ⟨twoDiscs V₁ V₂, (0 : Fin 2), (1 : Fin 2), (by decide : (0 : Fin 2) ≠ 1), rfl, rfl, rfl, rfl⟩

/-- The labeling without discs, which every oriented surface has. -/
def empty {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] (o : Manifold.Orientation (𝓡 2) S) (A : Type*) :
    SurfaceLabeling o A where
  n := 0
  disc i := i.elim0
  contMDiff i := i.elim0
  isEmbedding i := i.elim0
  isPreserving i := i.elim0
  pairwise_disjoint i := i.elim0
  label i := i.elim0

/-- The reflected disc, with a label `V`: a labeling of the plane with the orientation opposite
to the standard one. -/
def reflected (V : A) : SurfaceLabeling (-Manifold.Orientation.euclidean 2) A where
  n := 1
  disc _ := reflect Disc
  contMDiff _ := contMDiff_reflect Disc
  isEmbedding _ := isEmbedding_reflect Disc
  isPreserving _ := preserves_neg_reflect Disc discOrientation discOrientation_preserves_val
  pairwise_disjoint i j hij := absurd (Subsingleton.elim i j) hij
  label _ := V

end Examples

/-! ### What is not a labeling -/

section NonExamples

variable (A : Type*)

/-- The unit discs about `(0, 0)` and `(1, 0)` overlap, so no labeling of the plane has both
among its discs. -/
theorem not_exists_overlapping :
    ¬ ∃ X : SurfaceLabeling (Manifold.Orientation.euclidean 2) A, ∃ i j, i ≠ j ∧
      X.disc i = shift Disc 0 ∧ X.disc j = shift Disc (EuclideanSpace.single 0 1) := by
  rintro ⟨X, i, j, hij, hi, hj⟩
  have h : Disjoint (range (X.disc i)) (range (X.disc j)) := X.pairwise_disjoint hij
  rw [hi, hj, range_shift_ball, range_shift_ball] at h
  have hx : (EuclideanSpace.single 0 (1 / 2) : EuclideanSpace ℝ (Fin 2)) ∈
      ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_ball, dist_zero_right, PiLp.norm_single]
    norm_num
  have hy : (EuclideanSpace.single 0 (1 / 2) : EuclideanSpace ℝ (Fin 2)) ∈
      ball (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_ball, PiLp.dist_single_same, Real.dist_eq]
    norm_num [abs_lt]
  exact Set.disjoint_left.1 h hx hy

/-- The reflection of the disc in its horizontal axis reverses orientation, so it is not a disc
of any labeling of the plane with its standard orientation. -/
theorem not_exists_reflected :
    ¬ ∃ X : SurfaceLabeling (Manifold.Orientation.euclidean 2) A, ∃ i,
      X.disc i = reflect Disc := by
  rintro ⟨X, i, hi⟩
  exact not_preserves_reflect (hi ▸ X.isPreserving i)

end NonExamples

/-! ### Properties -/

section Properties

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {o : Manifold.Orientation (𝓡 2) S} {A : Type*}

/-- A disc of a labeling of a surface is not a disc of a labeling of the same surface with the
opposite orientation. -/
theorem disc_ne_disc_reverse (X : SurfaceLabeling o A) (Y : SurfaceLabeling (-o) A)
    (i : Fin X.n) (j : Fin Y.n) : X.disc i ≠ Y.disc j := by
  intro h
  have h1 := X.isPreserving i ⟨0, (mem_disc_iff 0).2 (by simp)⟩
  have h2 := Y.isPreserving j ⟨0, (mem_disc_iff 0).2 (by simp)⟩
  rw [← h] at h2
  exact h1.not_neg h2

/-- The discs of a labeling are injective. -/
theorem disc_injective (X : SurfaceLabeling o A) (i : Fin X.n) :
    Function.Injective (X.disc i) :=
  (X.isEmbedding i).injective

/-- The discs of a labeling are immersions: the differential at each point is bijective. -/
theorem bijective_mfderiv_disc (X : SurfaceLabeling o A) (i : Fin X.n) (p : Disc) :
    Function.Bijective (mfderiv (𝓡 2) (𝓡 2) (X.disc i) p) := by
  obtain ⟨B, hB, -⟩ := X.isPreserving i p
  have h : ⇑(mfderiv (𝓡 2) (𝓡 2) (X.disc i) p) = ⇑B := funext fun v ↦ (hB v).symm
  rw [h]
  exact B.bijective

/-- The curve `x⃗ᵢ` lies in the image of the `i`-th disc. -/
theorem discAxis_subset_range (X : SurfaceLabeling o A) (i : Fin X.n) :
    X.discAxis i ⊆ range (X.disc i) :=
  image_subset_range _ _

/-- The `i`-th disc sends a point of the open unit disc into `x⃗ᵢ` exactly when the point lies on
the horizontal axis. -/
theorem disc_mem_discAxis_iff (X : SurfaceLabeling o A) (i : Fin X.n) (p : Disc) :
    X.disc i p ∈ X.discAxis i ↔ (p : EuclideanSpace ℝ (Fin 2)) 1 = 0 :=
  (disc_injective X i).mem_set_image

/-- A disc of a labeling `X` sends a point of the open unit disc into the set `X⃗` exactly when
the point lies on the horizontal axis: the images of the other discs are disjoint from it. -/
theorem disc_mem_axis_iff (X : SurfaceLabeling o A) (i : Fin X.n) (p : Disc) :
    X.disc i p ∈ X.axis ↔ (p : EuclideanSpace ℝ (Fin 2)) 1 = 0 := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := mem_iUnion.1 h
    by_cases hij : i = j
    · subst hij
      exact (disc_mem_discAxis_iff X i p).1 hj
    · exact absurd (discAxis_subset_range X j hj)
        (Set.disjoint_left.1 (X.pairwise_disjoint hij) (mem_range_self p))
  · intro h
    exact mem_iUnion.2 ⟨i, (disc_mem_discAxis_iff X i p).2 h⟩

/-- The set `X⃗` meets the image of the `i`-th disc in the curve `x⃗ᵢ`. -/
theorem axis_inter_range (X : SurfaceLabeling o A) (i : Fin X.n) :
    X.axis ∩ range (X.disc i) = X.discAxis i := by
  ext q
  constructor
  · rintro ⟨hq, p, rfl⟩
    exact (disc_mem_discAxis_iff X i p).2 ((disc_mem_axis_iff X i p).1 hq)
  · intro hq
    exact ⟨mem_iUnion.2 ⟨i, hq⟩, discAxis_subset_range X i hq⟩

/-- The centre of each disc of a labeling `X` lies on `X⃗`. -/
theorem disc_zero_mem_axis (X : SurfaceLabeling o A) (i : Fin X.n) :
    X.disc i ⟨0, (mem_disc_iff 0).2 (by simp)⟩ ∈ X.axis :=
  (disc_mem_axis_iff X i _).2 (by simp)

/-- The labeling without discs has empty `X⃗`. -/
theorem axis_empty (o : Manifold.Orientation (𝓡 2) S) (A : Type*) :
    (empty o A).axis = ∅ := by
  simp [SurfaceLabeling.axis, empty]

end Properties

/-! ### Values of the axis on the examples -/

section Values

variable {A : Type*}

/-- For the unit disc about `c i` in the plane, `x⃗ᵢ` is the open horizontal segment of length
two with midpoint `c i`. -/
theorem discAxis_ofCentres {n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin 2))
    (hc : Pairwise fun i j ↦ 2 ≤ dist (c i) (c j)) (V : Fin n → A) (i : Fin n) :
    (ofCentres c hc V).discAxis i = {q | |q 0 - c i 0| < 1 ∧ q 1 = c i 1} := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hn : ‖(p : EuclideanSpace ℝ (Fin 2))‖ < 1 := (mem_disc_iff _).1 p.2
    have h0 : |(p : EuclideanSpace ℝ (Fin 2)) 0| ≤ ‖(p : EuclideanSpace ℝ (Fin 2))‖ :=
      PiLp.norm_apply_le (p : EuclideanSpace ℝ (Fin 2)) 0
    have hp' : (p : EuclideanSpace ℝ (Fin 2)) 1 = 0 := hp
    refine ⟨?_, ?_⟩
    · simpa [ofCentres] using lt_of_le_of_lt h0 hn
    · simp [ofCentres, hp']
  · rintro ⟨h0, h1⟩
    have hnorm : ‖q - c i‖ = |q 0 - c i 0| := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [h1, Real.sqrt_sq_eq_abs]
    refine ⟨⟨q - c i, (mem_disc_iff _).2 (hnorm ▸ h0)⟩, ?_, ?_⟩
    · change (q - c i) 1 = 0
      simp [h1]
    · simp [ofCentres]

/-- For unit discs in the plane about the points `c i`, the set `X⃗` is the union of the open
horizontal segments of length two with midpoints `c i`. -/
theorem axis_ofCentres {n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin 2))
    (hc : Pairwise fun i j ↦ 2 ≤ dist (c i) (c j)) (V : Fin n → A) :
    (ofCentres c hc V).axis = {q | ∃ i, |q 0 - c i 0| < 1 ∧ q 1 = c i 1} := by
  ext q
  constructor
  · intro h
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact ⟨i, (Set.ext_iff.1 (discAxis_ofCentres c hc V i) q).1 hi⟩
  · rintro ⟨i, hi⟩
    exact mem_iUnion.2 ⟨i, (Set.ext_iff.1 (discAxis_ofCentres c hc V i) q).2 hi⟩

/-- For the source's example, the unit discs about `(0, 0)` and `(3, 0)`, the set `X⃗` consists
of the two segments `(-1, 1) × {0}` and `(2, 4) × {0}`. -/
theorem axis_twoDiscs (V₁ V₂ : A) :
    (twoDiscs V₁ V₂).axis = {q | q 1 = 0 ∧ (|q 0| < 1 ∨ |q 0 - 3| < 1)} := by
  rw [twoDiscs, axis_ofCentres]
  ext q
  have h : (∃ i, |q 0 - centres i 0| < 1 ∧ q 1 = centres i 1) ↔
      q 1 = 0 ∧ (|q 0| < 1 ∨ |q 0 - 3| < 1) := by
    simp only [Fin.exists_fin_two, centres, Matrix.cons_val_zero, Matrix.cons_val_one]
    simp
    tauto
  exact h

/-- In the source's example the point `(t, 0)` lies on `X⃗` exactly when `t` is in `(-1, 1)` or in
`(2, 4)`. -/
theorem single_zero_mem_axis_twoDiscs_iff (V₁ V₂ : A) (t : ℝ) :
    EuclideanSpace.single 0 t ∈ (twoDiscs V₁ V₂).axis ↔ |t| < 1 ∨ |t - 3| < 1 := by
  rw [axis_twoDiscs]
  simp

/-- In the source's example no point `(0, t)` with `t ≠ 0` lies on `X⃗`. -/
theorem single_one_notMem_axis_twoDiscs (V₁ V₂ : A) {t : ℝ} (ht : t ≠ 0) :
    EuclideanSpace.single 1 t ∉ (twoDiscs V₁ V₂).axis := by
  rw [axis_twoDiscs]
  simp [ht]

end Values

end

end SurfaceLabelingSanity
