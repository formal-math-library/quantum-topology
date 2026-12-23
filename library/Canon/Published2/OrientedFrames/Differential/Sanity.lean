/-
Tests for the map of oriented frame bundles that a map of manifolds gives.
-/
import Canon.Lemmas.Links2.SpinStructure.OpenFrames
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Manifold.FrameBundle.Sanity
import Canon.Manifold.Orientation.Euclidean
import Canon.Published2.OrientedFrames.Differential

/-!
# Tests for the differential on frames

* the vectors and the base point of the image of a frame;
* the identity, composites and the change of a frame by a matrix;
* full rotations go to full rotations;
* the frames of an open subset are the frames of the manifold over its points;
* the dilation of Euclidean space by the factor `2` doubles the vectors of a frame, and the
  reflection of the line carries no frame to a frame.
-/

namespace Published2.OrientedFrames.DifferentialSanity

open scoped Manifold
open Manifold Module MulOpposite Matrix

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
  {M'' : Type*} [TopologicalSpace M''] [ChartedSpace H'' M''] [IsManifold I'' 1 M'']
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'}
  {o'' : Manifold.Orientation I'' M''} {f : M → M'} {g : M' → M''}

/-- Property. The image of a frame at `x` is a frame at `f x`. -/
theorem projection_differential (hf : o.Preserves o' f) (hc : ContMDiff I I' 1 f)
    (h : finrank ℝ E = finrank ℝ E') (p : OrientedFrameBundle o) :
    projection o' (differential hf hc h p) = f (projection o p) :=
  rfl

/-- Value. The vectors of the image of a frame are the images of its vectors under the
differential. -/
theorem vec_differential (hf : o.Preserves o' f) (hc : ContMDiff I I' 1 f)
    (h : finrank ℝ E = finrank ℝ E') (p : OrientedFrameBundle o) (i : Fin (finrank ℝ E')) :
    ((differential hf hc h p).vec i : E') = mfderiv I I' f p.1.1 (p.vec (Fin.cast h.symm i)) :=
  OrientedFrameBundle.vec_pushMap (hf := hf) (hc := hc) (h := h) p i

/-- Property. The identity of a manifold gives the identity of its frame bundle. -/
theorem differential_id (ho : o.Preserves o id) :
    differential ho contMDiff_id rfl = ContinuousMap.id (OrientedFrameBundle o) := by
  refine ContinuousMap.ext fun p => OrientedFrameBundle.eq_of_forall_vec_eq _ _ rfl fun i => ?_
  rw [vec_differential, mfderiv_id]
  rfl

/-- Property. A composite of maps gives the composite of the maps of frame bundles. -/
theorem differential_comp (hf : o.Preserves o' f) (hc : ContMDiff I I' 1 f)
    (h : finrank ℝ E = finrank ℝ E') (hg : o'.Preserves o'' g) (hc' : ContMDiff I' I'' 1 g)
    (h' : finrank ℝ E' = finrank ℝ E'') (hgf : o.Preserves o'' (g ∘ f)) :
    differential hgf (hc'.comp hc) (h.trans h') =
      (differential hg hc' h').comp (differential hf hc h) := by
  refine ContinuousMap.ext fun p => OrientedFrameBundle.eq_of_forall_vec_eq _ _ rfl fun i => ?_
  rw [vec_differential, mfderiv_comp _ ((hc'.mdifferentiable one_ne_zero) _)
    ((hc.mdifferentiable one_ne_zero) _)]
  change _ = ((differential hg hc' h' (differential hf hc h p)).vec i : E'')
  rw [vec_differential, vec_differential]
  rfl

/-- Property. A full rotation goes to a full rotation. -/
theorem isFullRotation_differential (hf : o.Preserves o' f) (hc : ContMDiff I I' 1 f)
    (h : finrank ℝ E = finrank ℝ E') {i j : Fin (finrank ℝ E)} {hij : i ≠ j}
    {γ : C(Circle, OrientedFrameBundle o)} (hγ : IsFullRotation i j hij γ) :
    IsFullRotation (Fin.cast h i) (Fin.cast h j) (fun e => hij (Fin.cast_injective h e))
      ((differential hf hc h).comp γ) := by
  obtain ⟨p, rfl⟩ := hγ
  exact ⟨_, OrientedFrameBundle.pushMap_comp_rotationLoop (hf := hf) (hc := hc) (h := h) p hij⟩

end General

section SameModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'} {f : M → M'}

/-- Property. The differential commutes with the change of a frame by a matrix. -/
theorem differential_smul (hf : o.Preserves o' f) (hc : ContMDiff I I' 1 f)
    (p : OrientedFrameBundle o) (A : GLPos (Fin (finrank ℝ E)) ℝ) :
    letI := rightAction o
    letI := rightAction o'
    differential hf hc rfl (op A • p) = op A • differential hf hc rfl p := by
  let := rightAction o
  let := rightAction o'
  refine OrientedFrameBundle.eq_of_forall_vec_eq _ _ rfl fun i => ?_
  rw [vec_differential]
  change (mfderiv I I' f p.1.1 (∑ k, A.1.1 k i • p.vec k) : E) =
    ∑ k, A.1.1 k i • (differential hf hc rfl p).vec k
  simp only [map_sum, map_smul]
  exact Finset.sum_congr rfl fun k _ => congrArg (fun v : E => A.1.1 k i • v)
    (vec_differential hf hc rfl p k).symm

end SameModel

section Restrict

universe u v

variable {E H : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type v} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- Example. The inclusion of an open subset identifies its frames with the frames of the manifold
over its points. -/
theorem range_differential_restrict (o : Manifold.Orientation I M) (U : TopologicalSpace.Opens M) :
    Set.range
        (differential (ManifoldOrientation.preserves_restrict o U) contMDiff_subtype_val rfl) =
      {p | projection o p ∈ U} := by
  refine Set.ext fun p => ⟨?_, fun hp => ?_⟩
  · rintro ⟨q, rfl⟩
    exact q.1.1.2
  · obtain ⟨γ, hγ⟩ := exists_lift_restrict U (ContinuousMap.const Unit p) fun _ => hp
    exact ⟨γ (), congrArg (fun c => c ()) hγ⟩

end Restrict

/-- The dilation of Euclidean space by the factor `2` preserves the orientation. -/
theorem preserves_dilation (n : ℕ) :
    (Manifold.Orientation.euclidean n).Preserves (Manifold.Orientation.euclidean n)
      fun x => (2 : ℝ) • x := fun x => by
  refine Orientation.preservesAt_of_det_mfderiv_pos (D := (2 : ℝ) • ContinuousLinearMap.id ℝ _) rfl
    rfl ?_ ?_
  · rw [mfderiv_eq_fderiv]
    exact ((hasFDerivAt_id x).const_smul (2 : ℝ)).fderiv
  · change 0 < LinearMap.det ((2 : ℝ) • LinearMap.id)
    rw [LinearMap.det_smul, LinearMap.det_id]
    positivity

/-- Example. The dilation `x ↦ 2x` of Euclidean space doubles the vectors of every frame. -/
theorem vec_differential_dilation (n : ℕ)
    (p : OrientedFrameBundle (Manifold.Orientation.euclidean n))
    (i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) :
    ((differential (preserves_dilation n)
      (contMDiff_iff_contDiff.2 (contDiff_const_smul (2 : ℝ))) rfl p).vec i :
        EuclideanSpace ℝ (Fin n)) = (2 : ℝ) • (p.vec i : EuclideanSpace ℝ (Fin n)) := by
  rw [vec_differential, mfderiv_eq_fderiv]
  exact congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => L (p.vec i))
    ((hasFDerivAt_id (𝕜 := ℝ) p.1.1).const_smul (2 : ℝ)).fderiv

/-- Non-example. The reflection `x ↦ -x` of the line does not preserve the orientation: it sends the
vector of no positively oriented frame to the vector of one. -/
theorem not_frame_reflection (p q : OrientedFrameBundle (Manifold.Orientation.euclidean 1)) :
    ¬ ∀ i, (q.vec i : EuclideanSpace ℝ (Fin 1)) =
      mfderiv (𝓡 1) (𝓡 1) (fun x : EuclideanSpace ℝ (Fin 1) => -x) p.1.1 (p.vec i) := by
  intro h
  obtain ⟨b, hb, hv⟩ := p.2
  obtain ⟨c, hc, hw⟩ := q.2
  let b' : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ (EuclideanSpace ℝ (Fin 1)) := b
  let c' : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ (EuclideanSpace ℝ (Fin 1)) := c
  have hD : ∀ v : EuclideanSpace ℝ (Fin 1),
      (show EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) from
        mfderiv (𝓡 1) (𝓡 1) (fun x : EuclideanSpace ℝ (Fin 1) => -x) p.1.1) v = (-1 : ℝ) • v := by
    intro v
    have h1 : mfderiv (𝓡 1) (𝓡 1) (fun x : EuclideanSpace ℝ (Fin 1) => -x) p.1.1 =
        -ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
      rw [mfderiv_eq_fderiv]
      exact (hasFDerivAt_id (𝕜 := ℝ) p.1.1).neg.fderiv
    rw [neg_one_smul]
    exact congrArg (fun L : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) => L v) h1
  have hbc : ∀ i, c' i = (-1 : ℝ) • b' i := fun i => by
    have h1 : (q.vec i : EuclideanSpace ℝ (Fin 1)) = c' i :=
      congrArg (fun v : TangentBundle (𝓡 1) (EuclideanSpace ℝ (Fin 1)) => v.2) (hw i)
    have h2 : (p.vec i : EuclideanSpace ℝ (Fin 1)) = b' i :=
      congrArg (fun v : TangentBundle (𝓡 1) (EuclideanSpace ℝ (Fin 1)) => v.2) (hv i)
    exact h1.symm.trans ((h i).trans ((hD _).trans (congrArg ((-1 : ℝ) • ·) h2)))
  have h3 : 0 < b'.det c' := (Basis.orientation_eq_iff_det_pos b' c').1 (hb.trans hc.symm)
  have h4 : b'.det c' = -1 := by
    rw [funext hbc, AlternatingMap.map_smul_univ, Basis.det_self]
    simp
  linarith

end Published2.OrientedFrames.DifferentialSanity
