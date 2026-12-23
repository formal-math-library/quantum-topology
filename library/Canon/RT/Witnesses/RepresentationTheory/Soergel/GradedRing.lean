import Canon.RepresentationTheory.Soergel.GradedRing
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

namespace RT.Witnesses.RepresentationTheory.Soergel.GradedRing

open MvPolynomial

variable (k : Type*) [CommRing k] {Λ : Type*} (deg : Λ → ℤ) (Y : Type*) [AddCommMonoid Y]
  [DecidableEq Y]

/-- The weight `α ↦ (0, n_α) ∈ Y × ℤ`: `h_α` in bidegree `(0, n_α)`. -/
def bideg (α : Λ) : Y × ℤ := (0, deg α)

/-- `S_k` graded by `Y × ℤ` with the trivial `Y`-grading, as additive subgroups. -/
noncomputable def bigrading (d : Y × ℤ) : AddSubgroup (MvPolynomial Λ k) :=
  (weightedHomogeneousSubmodule k (bideg deg Y) d).toAddSubgroup

/-- The `(Y × ℤ)`-grading of `S_k` is a graded ring structure (from Mathlib's weighted one). -/
noncomputable instance bigrading.gradedRing : GradedRing (bigrading k deg Y) where
  decompose' := (weightedDecomposition k (bideg deg Y)).decompose'
  left_inv := (weightedDecomposition k (bideg deg Y)).left_inv
  right_inv := (weightedDecomposition k (bideg deg Y)).right_inv
  one_mem := (WeightedHomogeneousSubmodule.gradedMonoid (R := k) (w := bideg deg Y)).one_mem
  mul_mem := (WeightedHomogeneousSubmodule.gradedMonoid (R := k) (w := bideg deg Y)).mul_mem

omit [DecidableEq Y] in
/-- The bi-weight of a monomial is `(0, weight)`. -/
theorem weight_bideg (m : Λ →₀ ℕ) :
    Finsupp.weight (bideg deg Y) m = (0, Finsupp.weight deg m) := by
  induction m using Finsupp.induction_linear with
  | zero => rfl
  | add f g hf hg => simp [hf, hg]
  | single a n => simp [Finsupp.weight_single, bideg]

/-- `S_k` itself, with positive degrees `n_α`, is a finite `(Y × ℤ)`-graded `S_k`-algebra. -/
theorem isFiniteBigradedAlgebra_self [Finite Λ] (hdeg : ∀ α, 0 < deg α) :
    IsFiniteBigradedAlgebra k deg Y (MvPolynomial Λ k) (bigrading k deg Y) where
  deg_pos := hdeg
  algebraMap_mem i p hp := by
    intro m hm
    rw [weight_bideg, hp hm]
  finite := Module.Finite.self _

/-- The model: `S = ℚ[h_1, h_2]` with `deg h_1 = deg h_2 = 2` (the doubled grading of
`Sym(𝔥^*)`, `𝔥` two-dimensional), graded by `ℤ × ℤ` with the trivial first grading, is a finite
`(ℤ × ℤ)`-graded `S`-algebra over itself.
See more: Andersen–Jantzen–Soergel, §E.6, opening paragraphs (`S_k` itself, trivially `Y`-graded).
Catalogue: rt-def-finite-graded-s-k-algebra. -/
theorem polyTwoVars_isFiniteBigradedAlgebra :
    IsFiniteBigradedAlgebra ℚ (fun _ : Fin 2 ↦ (2 : ℤ)) ℤ (MvPolynomial (Fin 2) ℚ)
      (bigrading ℚ (fun _ : Fin 2 ↦ (2 : ℤ)) ℤ) :=
  isFiniteBigradedAlgebra_self ℚ _ ℤ fun _ ↦ by norm_num

end RT.Witnesses.RepresentationTheory.Soergel.GradedRing
