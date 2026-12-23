import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Data.Bundle

/-!
# The orthogonal group acting on orthonormal frames

For a family `E` of real inner product spaces over `B`, an orthonormal frame is a point
`x : B` with an orthonormal basis of `E x` indexed by `Fin n`, equivalently a linear isometry
`u` from `ℝⁿ` onto `E x`; the frames form the total space `Bundle.OrthonormalFrameB n E` of the
family of sets of orthonormal bases of the fibres, with model fibre the orthogonal group.

`Bundle.OrthonormalFrameB.rotate h p` is the frame obtained from the frame `p` by precomposing
with the orthogonal matrix `h`: the base point is kept and the isometry `u` becomes `u ∘ h`,
so that the basis `b` becomes `j ↦ ∑ i, h i j • b i`. This is a right action of
`Matrix.orthogonalGroup (Fin n) ℝ`. The left action `g • p = rotate g⁻¹ p` that it gives is the
`MulAction` instance of `Canon.Topology.OrthonormalFrameBundle.Action`, and the principal
bundle that the frames form is `Bundle.orthonormalFrameBundle`.
-/

open Bundle

namespace Bundle

section Basis

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The columns of an orthogonal matrix, read as coefficients of linear combinations of an
orthonormal basis, give an orthonormal family. -/
theorem orthonormal_sum_smul (h : Matrix.orthogonalGroup (Fin n) ℝ)
    (b : OrthonormalBasis (Fin n) ℝ V) :
    Orthonormal ℝ (fun j => ∑ i, (h : Matrix (Fin n) (Fin n) ℝ) i j • b i) := by
  rw [orthonormal_iff_ite]
  intro j k
  have hjk := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp h.2) j) k
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hjk
  simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    orthonormal_iff_ite.mp b.orthonormal]
  simpa [mul_comm] using hjk

/-- The family obtained from an orthonormal basis by an orthogonal matrix spans. -/
theorem top_le_span_sum_smul (h : Matrix.orthogonalGroup (Fin n) ℝ)
    (b : OrthonormalBasis (Fin n) ℝ V) :
    ⊤ ≤ Submodule.span ℝ
      (Set.range (fun j => ∑ i, (h : Matrix (Fin n) (Fin n) ℝ) i j • b i)) := by
  have : FiniteDimensional ℝ V := Module.Finite.of_basis b.toBasis
  refine le_of_eq (Eq.symm ?_)
  refine LinearIndependent.span_eq_top_of_card_eq_finrank'
    (orthonormal_sum_smul h b).linearIndependent ?_
  exact (Module.finrank_eq_card_basis b.toBasis).symm

/-- The orthonormal basis `j ↦ ∑ i, h i j • b i` obtained from an orthonormal basis `b` and
an orthogonal matrix `h`: if `u` is the linear isometry from `ℝⁿ` with `u e_j = b j`, it is the
basis `j ↦ u (h e_j)` that the isometry `u ∘ h` gives. -/
noncomputable def precompBasis (h : Matrix.orthogonalGroup (Fin n) ℝ)
    (b : OrthonormalBasis (Fin n) ℝ V) : OrthonormalBasis (Fin n) ℝ V :=
  OrthonormalBasis.mk (v := fun j => ∑ i, (h : Matrix (Fin n) (Fin n) ℝ) i j • b i)
    (orthonormal_sum_smul h b) (top_le_span_sum_smul h b)

end Basis

section Frames

variable {B : Type*} (n : ℕ) (E : B → Type*)
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]

/-- The set of orthonormal frames of a family `E` of real inner product spaces over `B`:
pairs `⟨x, b⟩` of a point `x : B` and an orthonormal basis `b` of `E x` indexed by `Fin n`.
It is the total space of the family of sets of orthonormal bases of the fibres, with the
orthogonal group as model fibre. -/
def OrthonormalFrameB : Type _ :=
  TotalSpace (Matrix.orthogonalGroup (Fin n) ℝ) (fun x : B => OrthonormalBasis (Fin n) ℝ (E x))

variable {n E}

/-- The frame over `x` that an orthonormal basis of the fibre over `x` is. -/
def OrthonormalFrameB.mk (x : B) (b : OrthonormalBasis (Fin n) ℝ (E x)) : OrthonormalFrameB n E :=
  TotalSpace.mk x b

/-- The base point of a frame. -/
def OrthonormalFrameB.proj (p : OrthonormalFrameB n E) : B :=
  TotalSpace.proj p

/-- The orthonormal basis of the fibre over its base point that a frame consists of. -/
def OrthonormalFrameB.basis (p : OrthonormalFrameB n E) :
    OrthonormalBasis (Fin n) ℝ (E p.proj) :=
  TotalSpace.snd p

end Frames

variable {B : Type*} {n : ℕ} {E : B → Type*}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]

/-- The action of an orthogonal matrix `h` on an orthonormal frame by precomposition: the base
point is kept and the basis `b` of the fibre is replaced by `j ↦ ∑ i, h i j • b i`. In terms of
the isometry `u` from `ℝⁿ` onto the fibre that a frame gives, `u` is replaced by `u ∘ h`.

See more: lurie-classification-tft-cobordism-hypothesis p.52
See more: lurie-classification-tft-cobordism-hypothesis p.46
Convention: the orthogonal group acts on the right, a matrix h sending the isometry u to u ∘ h; the left action of a matrix g on frames is this action of g⁻¹. -/
noncomputable def OrthonormalFrameB.rotate (h : Matrix.orthogonalGroup (Fin n) ℝ)
    (p : OrthonormalFrameB n E) : OrthonormalFrameB n E :=
  .mk p.proj (precompBasis h p.basis)

end Bundle
