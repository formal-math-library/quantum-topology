/-
The bilinear form of a Coxeter group and the reflections of its roots.
-/
import Canon.Published3.Coxeter.Root
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# The bilinear form of a Coxeter group

The real vector space with a basis of simple roots on which a Coxeter group acts carries an
invariant symmetric bilinear form.  Each root belongs to a reflection of the group.

## Main definitions

* `Published3.Coxeter.bilinearForm M`: the bilinear form.
* `Published3.Coxeter.reflection M f`: the reflection that belongs to the root `f`.
-/

namespace Published3.Coxeter

variable {B : Type*} (M : CoxeterMatrix B)

/-- The **symmetric bilinear form** of a Coxeter matrix `M` on the space `V` with basis `(e_s)`: the
form with `⟨e_s, e_t⟩ = -cos (π / m_st)`, and `⟨e_s, e_t⟩ = -1` if `m_st` is infinite.

See more: paris-braid-groups-artin p.15
Convention: vectors are written by their coordinates in the basis; an infinite `m_st` is the entry `0` of `M`; the matrix is half of `CoxeterMatrix.geometricCartanMatrix`. -/
noncomputable def bilinearForm [Fintype B] [DecidableEq B] : LinearMap.BilinForm ℝ (B → ℝ) :=
  ((1 / 2 : ℝ) • M.geometricCartanMatrix).toBilin'

open Classical in
/-- The **reflection of a root** `f = w e_s`: the element `w s w⁻¹` of the Coxeter group, which acts
on `V` as the reflection that sends `f` to `-f`.

See more: standard notion (Fu, On paired root systems of Coxeter groups, arXiv:1301.3993, §3, (3.3))
Convention: the element does not depend on the choice of `w` and `s`; for a vector that is not a root it is `1`. -/
noncomputable def reflection [Finite B] (f : B → ℝ) : M.Group :=
  if h : ∃ w s, root M w s = f then h.choose * M.simple h.choose_spec.choose * h.choose⁻¹ else 1

end Published3.Coxeter
