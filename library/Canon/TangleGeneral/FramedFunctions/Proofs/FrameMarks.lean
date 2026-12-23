import Canon.CobordismGeneral.FramedFunctions.Proofs.RightInverse
import Canon.Lemmas.TangleGeneral.FrameMetric
import Canon.TangleGeneral.FramedFunctions.Proofs.FrameLabels
import Canon.TangleGeneral.Higher.Proofs.Classes.Basic

/-!
# Marks of frames with labels

A frame with lists of its values gives marks: the covectors which take these values on the frame
and vanish normally to it, and the inner product in which the frame is orthonormal and the normal
vectors are as before.  The frames of the same span which are orthonormal for it differ from the
frame by orthogonal matrices, and the covectors read there are the lists combined by these.

## Main definitions

* `TangleGeneral.FramedFunctions.coordMatrix v`: the coordinates of the vectors of a frame.
* `TangleGeneral.FramedFunctions.markCovectors v l`: the covectors of lists of values.

## Main results

* `TangleGeneral.FramedFunctions.markCovectors_dotProduct`
* `TangleGeneral.FramedFunctions.exists_orthogonal_of_orthonormal`
* `TangleGeneral.FramedFunctions.continuous_markCovectors`,
  `TangleGeneral.FramedFunctions.continuous_frameMetric_coordMatrix`
-/

open Set Canon.Bordism Matrix
open TangleGeneral.Higher (coordVector)

noncomputable section

namespace TangleGeneral.FramedFunctions

variable {k n : ℕ}

/-- The coordinates of the vectors of a frame, as the columns of a matrix. -/
def coordMatrix (k : ℕ) (v : Fin (n + 1) → Canon.Bordism.Ambient (n + 1)) :
    Matrix (Fin (k + (n + 1))) (Fin (n + 1)) ℝ :=
  fun j i ↦ coordVector (v i) j

/-- The coordinates of a combination of a frame. -/
theorem coordVector_combineFrame (v : Fin (n + 1) → Canon.Bordism.Ambient (n + 1))
    (a : Fin (n + 1) → Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    coordVector (combineFrame v a i) = coordMatrix k v *ᵥ a i := by
  funext j
  simp [combineFrame, coordVector, coordMatrix, mulVec, dotProduct, mul_comm,
    Finset.sum_apply, map_sum, map_smul, Prod.snd_sum]

/-- The coordinates of a frame in space are independent. -/
theorem injective_coordMatrix {v : Fin (n + 1) → Canon.Bordism.Ambient (n + 1)}
    (hv : IsFrameIn k v) : Function.Injective (coordMatrix k v).mulVec := by
  intro a b hab
  have h : coordVector (k := k) (combineFrame v (fun _ ↦ a - b) 0) = 0 := by
    rw [coordVector_combineFrame, mulVec_sub, sub_eq_zero]
    exact hab
  have hz : combineFrame v (fun _ ↦ a - b) 0 = 0 := by
    refine (prependTimesEquiv k (n + 1)).symm.map_eq_zero_iff.1 (Prod.ext (funext fun j ↦ ?_) h)
    change (combineFrame v (fun _ ↦ a - b) 0).1 (j + k) = 0
    simp [combineFrame, Prod.fst_sum, Finset.sum_apply, hv.2 _ (j + k) (Nat.le_add_left k j)]
  exact sub_eq_zero.1 (funext fun i ↦ Fintype.linearIndependent_iff.1 hv.1 _ hz i)

/-- The covectors which take given values on a frame and vanish normally to it. -/
def markCovectors (k : ℕ) (v : Fin (n + 1) → Canon.Bordism.Ambient (n + 1))
    (l : Fin (n + 1) → Fin (n + 1) → ℝ) : Fin (n + 1) → Fin (k + (n + 1)) → ℝ :=
  fun a ↦ l a ᵥ* frameLeftInverse (coordMatrix k v)

/-- The covectors read on combinations of the frame are the combined values. -/
theorem markCovectors_dotProduct {v : Fin (n + 1) → Canon.Bordism.Ambient (n + 1)}
    (hv : IsFrameIn k v) (l a : Fin (n + 1) → Fin (n + 1) → ℝ) (r i : Fin (n + 1)) :
    markCovectors k v l r ⬝ᵥ coordVector (combineFrame v a i) = l r ⬝ᵥ a i := by
  rw [markCovectors, coordVector_combineFrame, ← dotProduct_mulVec,
    frameLeftInverse_mulVec (injective_coordMatrix hv)]

/-- An orthonormal frame of the span of a frame is a combination by an orthogonal matrix. -/
theorem exists_orthogonal_of_orthonormal {v f : Fin (n + 1) → Canon.Bordism.Ambient (n + 1)}
    (hv : IsFrameIn k v) (hf : ∀ i, f i ∈ Submodule.span ℝ (range v))
    (h : ∀ i j, coordVector (k := k) (f i) ⬝ᵥ
      frameMetric (coordMatrix k v) *ᵥ coordVector (f j) = if i = j then 1 else 0) :
    ∃ a : Fin (n + 1) → Fin (n + 1) → ℝ, f = combineFrame v a ∧
      ∀ i j, a i ⬝ᵥ a j = if i = j then 1 else 0 := by
  refine ⟨frameMatrix k v f, (combineFrame_frameMatrix hv hf).symm, fun i j ↦ ?_⟩
  set a := frameMatrix k v f
  rw [← h i j, ← congrFun (combineFrame_frameMatrix hv hf) i,
    ← congrFun (combineFrame_frameMatrix hv hf) j, coordVector_combineFrame,
    coordVector_combineFrame, mulVec_mulVec, ← vecMul_transpose, ← dotProduct_mulVec,
    mulVec_mulVec, ← Matrix.mul_assoc, frameMetric_orthonormal (injective_coordMatrix hv),
    one_mulVec]

/-- The coordinates of frames vary continuously. -/
theorem continuous_coordMatrix : Continuous (coordMatrix (n := n) k) :=
  continuous_matrix fun j i ↦ (continuous_apply j).comp (continuous_snd.comp
    ((prependTimesEquiv k (n + 1)).symm.continuous.comp
      (continuous_apply i : Continuous fun v : Fin (n + 1) → Canon.Bordism.Ambient (n + 1) ↦ v i)))

variable {X : Type*} [TopologicalSpace X] {v : X → Fin (n + 1) → Canon.Bordism.Ambient (n + 1)}

/-- The covectors vary continuously. -/
theorem continuous_markCovectors (hv : Continuous v) (h : ∀ x, IsFrameIn k (v x))
    {l : X → Fin (n + 1) → Fin (n + 1) → ℝ} (hl : Continuous l) :
    Continuous fun x ↦ markCovectors k (v x) (l x) :=
  continuous_pi fun a ↦ ((continuous_apply a).comp hl).matrix_vecMul
    (continuousOn_frameLeftInverse.comp_continuous (continuous_coordMatrix.comp hv)
      fun x ↦ injective_coordMatrix (h x))

/-- The inner products vary continuously. -/
theorem continuous_frameMetric_coordMatrix (hv : Continuous v) (h : ∀ x, IsFrameIn k (v x)) :
    Continuous fun x ↦ frameMetric (coordMatrix k (v x)) :=
  continuousOn_frameMetric.comp_continuous (continuous_coordMatrix.comp hv)
    fun x ↦ injective_coordMatrix (h x)

end TangleGeneral.FramedFunctions
