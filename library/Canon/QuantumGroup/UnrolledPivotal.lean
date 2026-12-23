/-
The pivotal structure of the weight modules of the unrolled quantum group of `sl(2)`.
-/
import Canon.Hopf.FDRep.Pivotal
import Canon.Lemmas.QuantumGroup.UnrolledPivotalElement
import Canon.QuantumGroup.UnrolledTensor

/-!
# The pivotal structure of the weight modules of `U_q^H sl(2)`

At `q = exp (π i / r)` the element `K ^ (1 - r)` of the unrolled quantum group of `sl(2)` is
pivotal: it is group-like and conjugation by it is the square of the antipode. It makes the
monoidal category of weight modules pivotal.

## Main definitions

* `QuantumGroup.UnrolledSl2.WeightModuleB.instPivotalCategory`: the pivotal structure.
-/

open CategoryTheory

namespace QuantumGroup

namespace UnrolledSl2

namespace WeightModuleB

/-- The category of weight modules of the unrolled quantum group at `q = exp (π i / r)`, `r ≠ 0`, is
pivotal through the element `g = K ^ (1 - r)`, written `(K⁻¹) ^ (r - 1)`: the isomorphism `V ≅ V**`
sends `v` to the functional `φ ↦ φ (g v)`, so that the evaluation on `V ⊗ V*` is
`v ⊗ φ ↦ φ (K ^ (1 - r) v)`.

See more: gpt-modified-6j-symbols p.18
Convention: `q = exp (π i / r)` is the source's root for `k = 1`; `r = 1`, outside its range `r ≥ 2`, is allowed: there `g = 1`, and `E` and `F` act by zero. In full: the source gives the duality morphisms of `V ⊗ V*` and `V* ⊗ V`; those other than the ones of a right dual are the duality morphisms of `V*` composed with this isomorphism. Its `q` is `exp (k π i / r)` with `k` odd and prime to `r`; here `k = 1`. -/
noncomputable instance instPivotalCategory {r : ℕ} [NeZero r] :
    PivotalCategoryB (WeightModuleB r) where
  pivotalIso V := (isWeightModule r).isoMk
    (Hopf.FDRep.pivotalIso (g := Kinv ^ (r - 1)) (isPivotalElem_Kinv_pow (NeZero.ne r)) V.obj)
  pivotalIso_naturality f := by
    ext1
    exact Hopf.FDRep.pivotalIso_hom_naturality (isPivotalElem_Kinv_pow (NeZero.ne r)) f.hom
  pivotalIso_tensor V W := by
    ext1
    exact Hopf.FDRep.pivotalIso_hom_tensor (isPivotalElem_Kinv_pow (NeZero.ne r)) V.obj W.obj

end WeightModuleB

end UnrolledSl2

end QuantumGroup
