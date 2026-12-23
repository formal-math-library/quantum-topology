/-
The oriented frame bundle of a manifold as a principal bundle.
-/
import Canon.Lemmas.Manifold.FrameBundlePoint
import Canon.Manifold.RotationLoop
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# The oriented frame bundle as a principal bundle

The positively oriented frames of an oriented manifold `M` of dimension `n` form a principal
bundle over `M` for the group `GL⁺(n, ℝ)` of real matrices with positive determinant.  A matrix
acts on a frame from the right, by combining its vectors with the columns of the matrix.

## Main definitions

* `Published2.OrientedFrames.projection o`: the projection of the frame bundle to the manifold.
* `Published2.OrientedFrames.rightAction o`: the right action of `GL⁺(n, ℝ)` on frames.
* `Published2.OrientedFrames.translation p q h`: the matrix that carries the frame `p` to the
  frame `q` at the same point.
* `Published2.OrientedFrames.IsFullRotation i j h γ`: the loop of frames `γ` turns a frame once
  around in the plane of its vectors with the numbers `i` and `j`.
-/

open scoped Manifold
open Manifold Module MulOpposite Matrix

noncomputable section

namespace Published2.OrientedFrames

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {o : Manifold.Orientation I M}

/-- The **projection of the oriented frame bundle** of the manifold `M` with orientation `o`: the
continuous map to `M` that sends a frame `(x, (v_0, …, v_{n-1}))`, a positively oriented basis of
the tangent space at `x`, to the point `x`.

See more: standard textbooks
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.100.
See more: Freed, Bordism: Old and New, (9.13), with Exercises 9.5 and 9.12(iv)
Convention: of the frames of the tangent bundle only the positively oriented ones are taken. -/
def projection (o : Manifold.Orientation I M) : C(OrientedFrameBundle o, M) :=
  OrientedFrameBundle.proj

/-- The **right action of `GL⁺(n, ℝ)`** on the oriented frame bundle of a manifold of dimension
`n`.  A matrix `A` with positive determinant sends the frame `p = (v_0, …, v_{n-1})` to the frame
`p · A` at the same point whose `j`-th vector is `∑ i, A i j • v_i`.  As an action from the right
it is written `op A • p`, with the opposite group.

See more: standard textbooks
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.100.
See more: Freed, Bordism: Old and New, (9.13), with Exercises 9.5 and 9.12(iv)
Convention: the columns of the matrix are the coordinates of the new vectors in the old frame; of the group `GL(n, ℝ)` the matrices of positive determinant are taken, as they preserve the orientation of a frame. -/
@[implicit_reducible]
def rightAction (o : Manifold.Orientation I M) :
    MulAction (GLPos (Fin (finrank ℝ E)) ℝ)ᵐᵒᵖ (OrientedFrameBundle o) where
  smul A p := ⟨(p.1.1, fun j => ⟨p.1.1, ∑ i, A.unop.1.1 i j • p.vec i⟩), by
    obtain ⟨b, hb, hv⟩ := p.2
    have hvec : ∀ i, p.vec i = b i := fun i => by
      change (p.1.2 i).2 = b i
      rw [hv i]
    simp only [hvec]
    exact OrientedFrameBundle.isOrientedFrame_sum_smul b hb A.unop.2⟩
  one_smul p := by
    refine Subtype.ext (Prod.ext rfl (funext fun j => ?_))
    rw [← p.totalSpaceMk_vec j]
    refine congrArg (Bundle.TotalSpace.mk p.1.1) ?_
    change ∑ i, (1 : Matrix (Fin (finrank ℝ E)) (Fin (finrank ℝ E)) ℝ) i j • p.vec i = p.vec j
    simp [Matrix.one_apply]
  mul_smul A B p := by
    refine Subtype.ext (Prod.ext rfl (funext fun j => ?_))
    refine congrArg (Bundle.TotalSpace.mk p.1.1) ?_
    change ∑ i, (B.unop.1.1 * A.unop.1.1) i j • p.vec i =
      ∑ k, A.unop.1.1 k j • ∑ i, B.unop.1.1 i k • p.vec i
    simp only [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by rw [mul_comm]

/-- Two frames `p` and `q` at the same point of the manifold differ by exactly one matrix of
positive determinant: `q = p · A`. -/
theorem existsUnique_smul_eq (p q : OrientedFrameBundle o)
    (h : projection o p = projection o q) :
    letI := rightAction o
    ∃! A : GLPos (Fin (finrank ℝ E)) ℝ, op A • p = q := by
  let := rightAction o
  obtain ⟨⟨⟨y, w⟩, c, hc, hw⟩, rfl⟩ : ∃ q' : OrientedFrameBundle o, q' = q := ⟨q, rfl⟩
  obtain rfl : p.1.1 = y := h
  obtain ⟨b, hb, hv⟩ := p.2
  have hvec : ∀ i, p.vec i = b i := fun i => by
    change (p.1.2 i).2 = b i
    rw [hv i]
  have hdet : 0 < (b.toMatrix c).det := by
    rw [← Basis.det_apply]
    exact (Basis.orientation_eq_iff_det_pos b c).1 (hb.trans hc.symm)
  refine ⟨⟨GeneralLinearGroup.mkOfDetNeZero (b.toMatrix c) hdet.ne', hdet⟩, ?_, fun A hA => ?_⟩
  · refine Subtype.ext (Prod.ext rfl (funext fun j => ?_))
    refine Eq.trans (congrArg (Bundle.TotalSpace.mk p.1.1) ?_) (hw j).symm
    change ∑ i, b.toMatrix c i j • p.vec i = c j
    simp only [hvec]
    exact b.sum_toMatrix_smul_self c j
  · refine Subtype.ext (Units.ext (Matrix.ext fun i j => ?_))
    have h1 := congrFun (congrArg (fun q : OrientedFrameBundle o => q.1.2) hA) j
    have h2 : ∑ k, A.1.1 k j • p.vec k = c j := Bundle.TotalSpace.mk_inj.1 (h1.trans (hw j))
    simp only [hvec] at h2
    change A.1.1 i j = b.toMatrix c i j
    rw [Basis.toMatrix_apply, ← h2, map_sum, Finset.sum_apply']
    simp [Finsupp.single_apply]

/-- The **translation function** of the oriented frame bundle of a manifold of dimension `n`, as a
principal bundle for `GL⁺(n, ℝ)`: for two positively oriented frames `p` and `q` at the same point,
the matrix `A` of positive determinant with `q = p · A`.  There is exactly one, by
`existsUnique_smul_eq`; its `j`-th column has the coordinates of the `j`-th vector of `q` in the
frame `p`.

See more: standard textbooks -/
def translation (p q : OrientedFrameBundle o) (h : projection o p = projection o q) :
    GLPos (Fin (finrank ℝ E)) ℝ :=
  (existsUnique_smul_eq p q h).choose

/-- The translation function carries the first frame to the second: `p · translation p q h = q`. -/
theorem smul_translation (p q : OrientedFrameBundle o) (h : projection o p = projection o q) :
    letI := rightAction o
    op (translation p q h) • p = q :=
  (existsUnique_smul_eq p q h).choose_spec.1

/-- The loop `γ` of positively oriented frames is a **full rotation** in the plane of the vectors
with the different numbers `i` and `j`: for some frame `p = (v_0, …, v_{n-1})`, the frame `γ z`,
with `z` on the unit circle, is obtained from `p` by turning the plane of `v_i` and `v_j` by the
angle of `z`, from `v_i` towards `v_j`.  It is `Manifold.OrientedFrameBundle.rotationLoop p i j h`:
the base point and the other vectors stay, and the `i`-th and the `j`-th vector of `γ z` are
`(Re z) v_i + (Im z) v_j` and `-(Im z) v_i + (Re z) v_j`.

See more: freed-teleman-gapped-boundary-3d p.23
Convention: the frame is turned from its `i`-th towards its `j`-th vector; any dimension `n ≥ 2`, and frames that need not be orthonormal. -/
def IsFullRotation (i j : Fin (finrank ℝ E)) (h : i ≠ j) (γ : C(Circle, OrientedFrameBundle o)) :
    Prop :=
  ∃ p : OrientedFrameBundle o, γ = OrientedFrameBundle.rotationLoop p i j h

end Published2.OrientedFrames
