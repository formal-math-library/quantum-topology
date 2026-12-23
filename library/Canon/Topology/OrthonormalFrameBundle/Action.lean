import Mathlib.Topology.Instances.Matrix
import Canon.Lemmas.Topology.VectorBundleSum
import Canon.Lemmas.Topology.OrthonormalFrameRotate

/-!
# The space of orthonormal frames and the continuous action of `O(n)` on it

For a family `E` of real inner product spaces over a space `B` whose total space carries a
topology, the set `Bundle.OrthonormalFrameB n E` of orthonormal frames gets the topology
induced from `B × (Fin n → TotalSpace F E)`, where `F = EuclideanSpace ℝ (Fin n)`, and the
left action `g • p = Bundle.OrthonormalFrameB.rotate g⁻¹ p` of
`Matrix.orthogonalGroup (Fin n) ℝ` as a `MulAction`, continuous for a vector bundle `E`.
-/

open Bundle

namespace Bundle.OrthonormalFrameB

variable {B : Type*} {n : ℕ} {E : B → Type*}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]

/-- The topology on the space of orthonormal frames: the coarsest one for which the base
point and the vectors of the frame, as points of the total space of `E`, are continuous. -/
noncomputable instance instTopologicalSpace [TopologicalSpace B]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)] :
    TopologicalSpace (OrthonormalFrameB n E) :=
  .induced (fun p => (p.proj, fun i => (⟨p.proj, p.basis i⟩ :
    TotalSpace (EuclideanSpace ℝ (Fin n)) E))) inferInstance

/-- The orthogonal group acts on orthonormal frames on the left: a matrix `g` acts as the
precomposition `rotate g⁻¹` with its inverse. -/
noncomputable instance instMulAction : MulAction (Matrix.orthogonalGroup (Fin n) ℝ)
    (OrthonormalFrameB n E) where
  smul g p := rotate g⁻¹ p
  one_smul p := by
    change rotate 1⁻¹ p = p
    rw [inv_one, one_rotate]
  mul_smul g h p := by
    change rotate (g * h)⁻¹ p = rotate g⁻¹ (rotate h⁻¹ p)
    rw [mul_inv_rev, mul_rotate]

/-- The left action is `rotate` of the inverse matrix. -/
theorem smul_eq_rotate (g : Matrix.orthogonalGroup (Fin n) ℝ) (p : OrthonormalFrameB n E) :
    g • p = rotate g⁻¹ p := rfl

/-- `rotate` is the left action of the inverse matrix. -/
theorem rotate_eq_smul (h : Matrix.orthogonalGroup (Fin n) ℝ) (p : OrthonormalFrameB n E) :
    rotate h p = h⁻¹ • p := by
  rw [smul_eq_rotate, inv_inv]

/-- The left action is free: an orthogonal matrix is determined by what it does to one
frame. -/
theorem smul_left_injective (p : OrthonormalFrameB n E) :
    Function.Injective (fun g : Matrix.orthogonalGroup (Fin n) ℝ => g • p) :=
  fun _ _ h => inv_injective (rotate_left_injective p h)

/-- The action does not move base points. -/
theorem smul_proj (g : Matrix.orthogonalGroup (Fin n) ℝ) (p : OrthonormalFrameB n E) :
    (g • p).proj = p.proj := rfl

/-- The basis of `g • p` is the rotated basis. -/
theorem smul_basis (g : Matrix.orthogonalGroup (Fin n) ℝ) (p : OrthonormalFrameB n E) :
    (g • p).basis = rotateBasis g p.basis := rfl

variable [TopologicalSpace B] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]

/-- The topology of the space of frames is induced by the base point and the frame vectors. -/
theorem isInducing_toProd : Topology.IsInducing (fun p : OrthonormalFrameB n E =>
    (p.proj, fun i => (⟨p.proj, p.basis i⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E))) :=
  ⟨rfl⟩

/-- The projection of the space of frames to the base is continuous. -/
theorem continuous_proj : Continuous (proj : OrthonormalFrameB n E → B) :=
  continuous_fst.comp isInducing_toProd.continuous

/-- Each vector of a frame depends continuously on the frame. -/
theorem continuous_basis_apply (i : Fin n) :
    Continuous (fun p : OrthonormalFrameB n E =>
      (⟨p.proj, p.basis i⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E)) :=
  (continuous_apply i).comp (continuous_snd.comp isInducing_toProd.continuous)

variable [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]

/-- The action of the orthogonal group on the frames of a vector bundle is continuous. -/
instance instContinuousSMul :
    ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) (OrthonormalFrameB n E) := by
  refine ⟨isInducing_toProd.continuous_iff.mpr ?_⟩
  change Continuous (fun q : Matrix.orthogonalGroup (Fin n) ℝ × OrthonormalFrameB n E =>
    (q.2.proj, fun j => (⟨q.2.proj, (q.1 • q.2).basis j⟩ :
      TotalSpace (EuclideanSpace ℝ (Fin n)) E)))
  refine Continuous.prodMk (continuous_proj.comp continuous_snd) ?_
  refine continuous_pi (fun j => ?_)
  have h := continuous_totalSpace_sum_smul (F := EuclideanSpace ℝ (Fin n)) (E := E)
    (Y := Matrix.orthogonalGroup (Fin n) ℝ × OrthonormalFrameB n E)
    (Finset.univ : Finset (Fin n)) (f := fun q => q.2.proj)
    (continuous_proj.comp continuous_snd)
    (c := fun i q => (q.1 : Matrix (Fin n) (Fin n) ℝ) j i)
    (v := fun i q => q.2.basis i)
    (fun i _ => ?_) (fun i _ => (continuous_basis_apply i).comp continuous_snd)
  · exact h.congr (fun q => congrArg (TotalSpace.mk _) (rotateBasis_apply _ _ _).symm)
  · have hval : Continuous (fun g : Matrix.orthogonalGroup (Fin n) ℝ =>
        (g : Matrix (Fin n) (Fin n) ℝ)) := continuous_subtype_val
    exact (continuous_apply i).comp ((continuous_apply j).comp (hval.comp continuous_fst))

end Bundle.OrthonormalFrameB
