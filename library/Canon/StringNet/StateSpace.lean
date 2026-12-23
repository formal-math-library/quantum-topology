import Canon.StringNet.Basic
import Canon.TensorCat.Simples
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-!
# The state space of a cell decomposition

For a combinatorial map `M`, the combinatorial form of a cell decomposition `Δ` of a closed
oriented surface `Σ`, and a linear monoidal category `C` with duals, this file defines the state
space `H(Σ, Δ)` of the Turaev–Viro model: the sum, over the labellings of the edges of `Δ` by
simple objects, of the tensor products over the 2-cells of the spaces of morphisms from the unit
object to the product of the labels of the sides of the 2-cell.

## Main definitions

* `StringNet.labelSpace`: for a labelling of the edges by classes of simple objects, the tensor
  product over the faces of the spaces of vertex colours of the faces.
* `StringNet.labelSumSpace`: the sum of these spaces over the labellings, for any choice of a
  dart for every face.
* `StringNet.stateSpace`: the state space `H(Σ, Δ)`, this sum for a choice of a side of every
  face.
* `StringNet.labelIncl`: the inclusion of the summand of a labelling.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory TensorCat
open scoped TensorProduct DirectSum

/-- The summand of the state space for a labelling `l` of the edges by isomorphism classes of
simple objects: the tensor product over the faces `f` of the spaces of morphisms from the unit
object to the product of the labels of the sides of `f`, taken counterclockwise from the side
`base f`. A side that is the positive dart of its edge contributes the chosen representative of
the label of the edge, a side that is the other dart contributes the right dual of that
representative. -/
def labelSpace (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [RightRigidCategory C] {D V E F : Type t} [Finite D]
    (M : CombinatorialMapB D V E F) (o : Orientation M) (base : F → D)
    (l : E → SimpleClass C) : Type _ :=
  ⨂[k] f : F, (𝟙_ C ⟶ boundaryWord M o base (fun e => (l e).out) f)

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : F → D)

noncomputable instance (l : E → SimpleClass C) : AddCommGroup (labelSpace k C M o base l) := by
  delta labelSpace
  infer_instance

noncomputable instance (l : E → SimpleClass C) : Module k (labelSpace k C M o base l) := by
  delta labelSpace
  infer_instance

/-- The sum, over the labellings of the edges by isomorphism classes of simple objects, of the
tensor products `StringNet.labelSpace`, for any dart `base f` attached to every face `f`: the
factor of `f` is read around the face of `base f`. Constructions on state spaces are made on
this space, and it is the state space of `M` when every `base f` is a side of `f`. -/
def labelSumSpace : Type _ :=
  ModuleCat.of k (⨁ l : E → SimpleClass C, labelSpace k C M o base l)

noncomputable instance : AddCommGroup (labelSumSpace k C M o base) := by
  delta labelSumSpace
  exact inferInstanceAs (AddCommGroup (⨁ l : E → SimpleClass C, labelSpace k C M o base l))

noncomputable instance : Module k (labelSumSpace k C M o base) := by
  delta labelSumSpace
  exact inferInstanceAs (Module k (⨁ l : E → SimpleClass C, labelSpace k C M o base l))

open Classical in
/-- The inclusion of the summand of the labelling `l` in the state space. -/
noncomputable def labelIncl (l : E → SimpleClass C) :
    labelSpace k C M o base l →ₗ[k] labelSumSpace k C M o base :=
  DirectSum.lof k (E → SimpleClass C) (fun l => labelSpace k C M o base l) l

/-- The state space `H(Σ, Δ)` of the cell decomposition `M` for the category `C`, written with
an orientation `o` of the edges and a first side `base.1 f` of every face `f`, a dart of `f`:
the direct sum, over the labellings `l` of the edges by isomorphism classes of simple objects,
of the tensor product over the faces `f` of the spaces of morphisms from the unit object to the
product `l(e₁) ⊗ ⋯ ⊗ l(eₙ)` of the labels of the sides `e₁, …, eₙ` of `f`, taken
counterclockwise from the side `base.1 f`. It is the underlying type of this direct sum of
vector spaces over `k`, with its structure of a vector space.

See more: kirillov-string-net-turaev-viro p.10
Convention: `C`: any linear monoidal category with right duals; a positive side gets the chosen object of its class, the other one its right dual; sides run from `base`; other first sides for pivotal, other orientations for multifusion `C`, give isomorphic spaces; products end with `𝟙_ C`. -/
abbrev stateSpace (base : {b : F → D // ∀ f, M.face (b f) = f}) : Type _ :=
  labelSumSpace k C M o base.1

end StringNet
