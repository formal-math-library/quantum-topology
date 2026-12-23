/-
Tests for the oriented frame bundle as a principal bundle.
-/
import Canon.Lemmas.Links2.OrientedFrames.FullRotation
import Canon.Lemmas.Links2.OrientedFrames.PrincipalBundle
import Canon.Lemmas.FurtherProofs.SkeinCount.ImmersedThreefold
import Canon.Manifold.FrameBundle.Sanity
import Canon.Manifold.RotationLoop.Sanity
import Canon.Manifold.SpinStructure.Sanity
import Canon.Published2.OrientedFrames.Principal

/-!
# Tests for the oriented frame bundle as a principal bundle

* the frame bundle of a manifold of positive dimension is a principal bundle for `GL⁺(n, ℝ)`: the
  projection is onto, and the group acts freely and transitively on its fibres, in a continuous way;
  a matrix of negative determinant carries no frame to a frame;
* the translation function: its value on a frame and the frame turned by a right angle, the rule for
  three frames, its behaviour under the action and its continuity;
* a full rotation stays over one point, turns the `i`-th vector to the `j`-th one in a quarter turn,
  and is not constant; run backwards it is a full rotation from the `j`-th towards the `i`-th
  vector; the full rotations generate the fundamental group of the fibre, and in Euclidean space
  `ℝ³` none of them is contractible.
-/

namespace Published2.OrientedFrames.PrincipalSanity

open scoped Manifold
open Manifold Module MulOpposite Matrix

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {o : Manifold.Orientation I M}

/-- Property. The oriented frame bundle of a manifold of positive dimension is a principal bundle
for the group of matrices of positive determinant. -/
theorem isRightPrincipalBundle (o : Manifold.Orientation I M) (hE : 0 < finrank ℝ E) :
    letI := rightAction o
    IsRightPrincipalBundle (GLPos (Fin (finrank ℝ E)) ℝ) (projection o) :=
  isRightPrincipalBundle_projection o hE

/-- Property. In positive dimension every point carries a positively oriented frame. -/
theorem projection_surjective (o : Manifold.Orientation I M) (hE : 0 < finrank ℝ E) :
    Function.Surjective (projection o) :=
  fun x => OrientedFrameBundle.exists_proj_eq o hE x

/-- Property. The vectors of a frame are tangent to the manifold at the image of the frame under the
projection. -/
theorem proj_vector (p : OrientedFrameBundle o) (i : Fin (finrank ℝ E)) :
    (p.1.2 i).proj = projection o p := by
  rw [← OrientedFrameBundle.totalSpaceMk_vec]
  rfl

/-- Property. Two frames lie over the same point exactly when a matrix of positive determinant
carries one to the other: the orbits of the action are the fibres. -/
theorem projection_eq_iff (p q : OrientedFrameBundle o) :
    letI := rightAction o
    projection o p = projection o q ↔ ∃ A : GLPos (Fin (finrank ℝ E)) ℝ, op A • p = q :=
  ⟨fun h => (existsUnique_smul_eq p q h).exists, by rintro ⟨A, rfl⟩; rfl⟩

/-- Property. The action is free: only the identity matrix fixes a frame. -/
theorem smul_eq_self_iff (p : OrientedFrameBundle o) (A : GLPos (Fin (finrank ℝ E)) ℝ) :
    letI := rightAction o
    op A • p = p ↔ A = 1 := by
  let := rightAction o
  refine ⟨fun h => (existsUnique_smul_eq p p rfl).unique h ?_, ?_⟩
  · change op (1 : GLPos (Fin (finrank ℝ E)) ℝ) • p = p
    rw [op_one, one_smul]
  · rintro rfl
    rw [op_one, one_smul]

/-- Link. The frame `p · A` is the frame whose vectors have the columns of `A` as coordinates in the
frame `p`. -/
theorem smul_eq_frameOfMatrix (p : OrientedFrameBundle o) (A : GLPos (Fin (finrank ℝ E)) ℝ) :
    letI := rightAction o
    op A • p = OrientedFrameBundle.frameOfMatrix p ⟨A.1.1, A.2⟩ :=
  rfl

/-- Value. The identity matrix with `c` added to the entry in row `i` and column `j` adds `c` times
the `i`-th vector of a frame to the `j`-th vector and leaves the others. -/
theorem smul_transvection (p : OrientedFrameBundle o) (i j : Fin (finrank ℝ E)) (c : ℝ)
    (A : GLPos (Fin (finrank ℝ E)) ℝ) (hA : A.1.1 = Matrix.transvection i j c)
    (k : Fin (finrank ℝ E)) :
    letI := rightAction o
    ((op A • p).vec k : E) = if k = j then (p.vec j : E) + c • p.vec i else p.vec k := by
  change (∑ m, A.1.1 m k • p.vec m : E) = _
  have h1 : ∀ m, Matrix.transvection i j c m k • (p.vec m : E) =
      (if m = k then (p.vec k : E) else 0) +
        if m = i then if k = j then c • (p.vec i : E) else 0 else 0 := by
    intro m
    rw [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, add_smul, Matrix.single_apply]
    congr 1
    · by_cases hm : m = k
      · subst hm
        simp
      · simp [hm]
    · by_cases hm : m = i
      · subst hm
        by_cases hk : k = j
        · simp [hk]
        · simp [hk, Ne.symm hk]
      · simp [hm, Ne.symm hm]
  rw [hA]
  refine (Finset.sum_congr rfl fun m _ => h1 m).trans (Finset.sum_add_distrib.trans ?_)
  by_cases hk : k = j
  · subst hk
    simp
  · simp [hk]

/-- Non-example. The diagonal matrix with one entry `-1`, of negative determinant, carries no frame
to a frame. -/
theorem not_frame_of_neg (p : OrientedFrameBundle o) (i : Fin (finrank ℝ E)) :
    ¬ ∃ q : OrientedFrameBundle o, ∀ k, q.1.2 k =
      (⟨projection o p, if k = i then -p.vec k else p.vec k⟩ : TangentBundle I M) :=
  OrientedFrameBundle.not_frame_neg_single p i

/-- Value. The translation function between a frame and the moved frame is the matrix. -/
theorem translation_smul (p : OrientedFrameBundle o) (A : GLPos (Fin (finrank ℝ E)) ℝ) :
    letI := rightAction o
    translation p (op A • p) rfl = A := by
  let := rightAction o
  exact (existsUnique_smul_eq p (op A • p) rfl).unique (smul_translation p (op A • p) rfl) rfl

/-- Property. The translation functions of three frames at one point multiply. -/
theorem translation_mul (p q r : OrientedFrameBundle o) (h : projection o p = projection o q)
    (h' : projection o q = projection o r) :
    translation p q h * translation q r h' = translation p r (h.trans h') := by
  let := rightAction o
  refine (existsUnique_smul_eq p r (h.trans h')).unique ?_ (smul_translation p r _)
  change op (translation p q h * translation q r h') • p = r
  rw [op_mul, mul_smul, smul_translation p q h, smul_translation q r h']

/-- Property. The translation function is continuous in the two frames. -/
theorem translation_continuous (o : Manifold.Orientation I M) :
    Continuous fun z : {z : OrientedFrameBundle o × OrientedFrameBundle o //
      projection o z.1 = projection o z.2} => translation z.1.1 z.1.2 z.2 :=
  continuous_translation o

/-- Value. From a frame to the frame turned by a right angle, from the `i`-th towards the `j`-th
vector, the `i`-th column of the translation function is the `j`-th unit vector: the `i`-th vector
of the turned frame is the `j`-th vector of the frame. -/
theorem translation_quarter (p : OrientedFrameBundle o) (i j k : Fin (finrank ℝ E)) (h : i ≠ j) :
    (translation p (OrientedFrameBundle.rotationLoop p i j h (Circle.exp (Real.pi / 2))) rfl).1.1
      k i = if k = j then 1 else 0 := by
  let z := Circle.exp (Real.pi / 2)
  have hdet : 0 < (Matrix.rotationLoop i j h z).1.det := (Matrix.rotationLoop i j h z).2
  let A : GLPos (Fin (finrank ℝ E)) ℝ :=
    ⟨GeneralLinearGroup.mkOfDetNeZero (Matrix.rotationLoop i j h z).1 hdet.ne', hdet⟩
  have hA : translation p (OrientedFrameBundle.rotationLoop p i j h z) rfl = A :=
    (existsUnique_smul_eq p (OrientedFrameBundle.rotationLoop p i j h z) rfl).unique
      (smul_translation p (OrientedFrameBundle.rotationLoop p i j h z) rfl)
      (OrientedFrameBundle.frameOfMatrix_rotationLoop p i j h z)
  rw [hA]
  change Matrix.planeRotation i j (z : ℂ) k i = _
  have hz : (z : ℂ) = Complex.I := by
    rw [Circle.coe_exp]
    push_cast
    exact Complex.exp_pi_div_two_mul_I
  rw [Matrix.planeRotation_apply, hz]
  by_cases hki : k = i
  · subst hki
    simp [h, h.symm]
  · by_cases hkj : k = j
    · subst hkj
      simp [hki]
    · simp [hki, hkj]

/-- Example. The rotation loop of a frame is a full rotation. -/
theorem isFullRotation_rotationLoop (p : OrientedFrameBundle o) (i j : Fin (finrank ℝ E))
    (h : i ≠ j) : IsFullRotation i j h (OrientedFrameBundle.rotationLoop p i j h) :=
  ⟨p, rfl⟩

/-- Property. A full rotation stays over one point. -/
theorem projection_fullRotation {i j : Fin (finrank ℝ E)} {h : i ≠ j}
    {γ : C(Circle, OrientedFrameBundle o)} (hγ : IsFullRotation i j h γ) (z : Circle) :
    projection o (γ z) = projection o (γ 1) := by
  obtain ⟨p, rfl⟩ := hγ
  rfl

/-- Value. After a quarter of a full rotation the `i`-th vector of the frame is where the `j`-th
vector was, and the `j`-th vector is where the opposite of the `i`-th was. -/
theorem fullRotation_quarter {i j : Fin (finrank ℝ E)} {h : i ≠ j}
    {γ : C(Circle, OrientedFrameBundle o)} (hγ : IsFullRotation i j h γ) :
    ((γ (Circle.exp (Real.pi / 2))).vec i : E) = (γ 1).vec j ∧
      ((γ (Circle.exp (Real.pi / 2))).vec j : E) = -((γ 1).vec i : E) := by
  obtain ⟨p, rfl⟩ := hγ
  rw [OrientedFrameBundle.rotationLoop_one]
  exact ⟨OrientedFrameBundle.vec_rotationLoop_quarter_left p i j h,
    OrientedFrameBundle.vec_rotationLoop_quarter_right p i j h⟩

/-- Non-example. A constant loop of frames is not a full rotation. -/
theorem not_isFullRotation_const (p : OrientedFrameBundle o) (i j : Fin (finrank ℝ E)) (h : i ≠ j) :
    ¬ IsFullRotation i j h (ContinuousMap.const Circle p) := fun hγ =>
  h (OrientedFrameBundle.vec_injective p (fullRotation_quarter hγ).1)

/-- Property. A full rotation run backwards is a full rotation from the `j`-th towards the `i`-th
vector. -/
theorem isFullRotation_inv {i j : Fin (finrank ℝ E)} {h : i ≠ j}
    {γ : C(Circle, OrientedFrameBundle o)} (hγ : IsFullRotation i j h γ) :
    IsFullRotation j i h.symm (γ.comp ⟨fun z => z⁻¹, continuous_inv⟩) := by
  obtain ⟨p, rfl⟩ := hγ
  refine ⟨p, ContinuousMap.ext fun z => OrientedFrameBundle.eq_of_forall_vec_eq _ _ rfl fun k => ?_⟩
  change OrientedFrameBundle.rotatedVec p i j z⁻¹ k = OrientedFrameBundle.rotatedVec p j i z k
  have h1 : ((z⁻¹ : Circle) : ℂ).re = (z : ℂ).re := by
    rw [Circle.coe_inv_eq_conj, Complex.conj_re]
  have h2 : ((z⁻¹ : Circle) : ℂ).im = -(z : ℂ).im := by
    rw [Circle.coe_inv_eq_conj, Complex.conj_im]
  unfold OrientedFrameBundle.rotatedVec
  rw [h1, h2]
  by_cases hki : k = i
  · subst hki
    rw [if_pos rfl, if_neg h, if_pos rfl, add_comm]
  · by_cases hkj : k = j
    · subst hkj
      rw [if_neg hki, if_pos rfl, if_pos rfl, neg_neg, add_comm]
    · rw [if_neg hki, if_neg hkj, if_neg hkj, if_neg hki]

/-- Property. The full rotations generate the fundamental group of the fibre: the classes of the
loops of frames over one point. -/
theorem closure_fullRotation (p₀ : OrientedFrameBundle o) :
    Subgroup.closure {g : FundamentalGroup (OrientedFrameBundle o) p₀ |
      ∃ (i j : Fin (finrank ℝ E)) (h : i ≠ j) (γ : C(Circle, OrientedFrameBundle o)),
        IsFullRotation i j h γ ∧ FundamentalGroup.RepresentsLoop g γ} =
      (FundamentalGroup.map (projection o) p₀).ker :=
  closure_isFullRotation p₀

end General

/-- Value. In Euclidean space `ℝ³` no full rotation is contractible in the frame bundle. -/
theorem fullRotation_not_nullhomotopic {i j : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))}
    {h : i ≠ j} {γ : C(Circle, OrientedFrameBundle (Manifold.Orientation.euclidean 3))}
    (hγ : IsFullRotation i j h γ) : ¬ γ.Nullhomotopic := by
  obtain ⟨p, rfl⟩ := hγ
  intro h0
  obtain ⟨σ⟩ := nonempty_spinStructure_space p
  obtain ⟨g, hg⟩ := SpinStructureB.exists_representsLoop_rotationLoop p i j h
  have h1 := SpinStructureB.apply_eq_neg_one σ hg
  rw [hg.eq_one_iff_nullhomotopic.2 h0, map_one] at h1
  exact absurd h1 (by decide)

end Published2.OrientedFrames.PrincipalSanity
