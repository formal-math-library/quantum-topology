import Canon.AlgebraicSet.Curve
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Quotient.Defs

/-!
# Adeles and the cohomology of a bundle on a curve

A vector bundle on a curve over `k` with the function field `K` is given by its generic fibre `V`, a
vector space over `K`, and by the subspaces `L x` of the vectors that are regular at the places `x`.
Its cohomology is computed with the functions from the places to `V` that are regular at almost
all places.

## Main definitions

* `Published3.FunctionField.adeles L`: the adeles of a family `L` of subspaces.
* `Published3.FunctionField.boundedAdeles L`: the adeles that are regular everywhere.
* `Published3.FunctionField.trivialAdeles L`: their sum with the constant functions.
* `Published3.FunctionField.globalSections L`, `Published3.FunctionField.H1 L`: the cohomology.
* `Published3.FunctionField.eulerCharacteristic L`: its Euler characteristic.
* `Published3.FunctionField.genus k K`: the genus of a function field.
-/

namespace Published3.FunctionField

open AlgebraicSet Module

variable {k K V : Type*} [Field k] [Field K] [Algebra k K] [AddCommGroup V] [Module k V]

/-- The space of **adeles** (répartitions) of a family `L` of subspaces of `V`, one for each place
of the field `K` over `k`: the functions that assign to every place `x` a vector of `V`, which lies
in `L x` for all but finitely many places `x`. For `V = K` and the local rings `L x` these are the
adeles of the field.

Original citation: Serre, Algebraic Groups and Class Fields.
See more: Montessinos, Algebraic algorithms for vector bundles over curves, arXiv:2403.09449, Definition
2.5.1, Definition 3.2.1; Takhtajan, Quantum field theories on algebraic curves I. Additive bosons,
arXiv:0812.0169
Convention: the values of an adele lie in `V` itself, and not in completions; the usual case has `V = K` and the local rings. -/
def adeles (L : Place k K → Submodule k V) : Submodule k (Place k K → V) where
  carrier := {r | ∀ᶠ x in Filter.cofinite, r x ∈ L x}
  add_mem' {r s} hr hs := by
    rw [Set.mem_ofPred_eq] at hr hs ⊢
    exact (hr.and hs).mono fun x h => add_mem h.1 h.2
  zero_mem' := by
    rw [Set.mem_ofPred_eq]
    exact .of_forall fun x => zero_mem (L x)
  smul_mem' c r hr := by
    rw [Set.mem_ofPred_eq] at hr ⊢
    exact hr.mono fun x h => (L x).smul_mem c h

/-- The adeles whose value at **every** place `x` lies in `L x`.

Original citation: Serre, Algebraic Groups and Class Fields.
See more: Montessinos, Algebraic algorithms for vector bundles over curves, arXiv:2403.09449, Definition
2.5.1, Definition 3.2.1; Sutherland, 18.785 Number theory I, Lecture 25 -/
def boundedAdeles (L : Place k K → Submodule k V) : Submodule k (adeles L) :=
  (Submodule.pi Set.univ L).submoduleOf (adeles L)

/-- The sum of the everywhere bounded adeles and of the constant functions with values in `V`: the
adeles that are equal to zero in the cohomology.

Original citation: Serre, Algebraic Groups and Class Fields.
See more: Montessinos, Algebraic algorithms for vector bundles over curves, arXiv:2403.09449, Definition
2.5.1, Definition 3.2.1; Takhtajan, Quantum field theories on algebraic curves I. Additive bosons,
arXiv:0812.0169
Convention: for an arbitrary family only the constant functions that are adeles are taken; for a vector bundle or a divisor on a curve, all of them are. -/
def trivialAdeles (L : Place k K → Submodule k V) : Submodule k (adeles L) :=
  boundedAdeles L ⊔
    (LinearMap.range (LinearMap.pi fun _ => .id : V →ₗ[k] Place k K → V)).submoduleOf (adeles L)

/-- The space `H⁰` of **global sections** of the family `L`: the vectors that lie in `L x` for every
place `x`.

Original citation: Serre, Algebraic Groups and Class Fields.
See more: Montessinos, Algebraic algorithms for vector bundles over curves, arXiv:2403.09449, Definition
2.5.1, Definition 3.2.1; Sutherland, 18.785 Number theory I, Lecture 25 -/
def globalSections (L : Place k K → Submodule k V) : Submodule k V :=
  ⨅ x, L x

/-- The **first cohomology** `H¹` of the family `L`: the adeles modulo the sum of the everywhere
bounded ones and the constant functions.

Original citation: Serre, Algebraic Groups and Class Fields.
See more: Montessinos, Algebraic algorithms for vector bundles over curves, arXiv:2403.09449, Definition
2.5.1, Definition 3.2.1; Sutherland, 18.785 Number theory I, Lecture 25 -/
abbrev H1 (L : Place k K → Submodule k V) : Type _ :=
  adeles L ⧸ trivialAdeles L

/-- The **Euler characteristic** of the family `L`: the dimension of `H⁰` minus that of `H¹`.

Original citation: Serre, Algebraic Groups and Class Fields.
See more: Montessinos, Algebraic algorithms for vector bundles over curves, arXiv:2403.09449, Definition
2.5.1, Definition 3.2.1; Takhtajan, Quantum field theories on algebraic curves I. Additive bosons,
arXiv:0812.0169
Convention: an infinite dimension counts as zero; for a vector bundle on a complete curve both are finite. -/
noncomputable def eulerCharacteristic (L : Place k K → Submodule k V) : ℤ :=
  finrank k (globalSections L) - finrank k (H1 L)

/-- The local ring of a place, the functions without a pole there, as a space over `k`. -/
def localRing (x : Place k K) : Submodule k K where
  __ := x.ring.toSubring.toAddSubgroup
  smul_mem' c f hf := by
    rw [Algebra.smul_def]
    exact mul_mem (x.algebraMap_mem c) hf

variable (k K) in
/-- The **genus** of a function field `K` of one variable over `k`: the dimension of the first
cohomology of the family of its local rings.

Original citation: Serre, Algebraic Groups and Class Fields.
See more: Montessinos, Algebraic algorithms for vector bundles over curves, arXiv:2403.09449, Definition
2.5.1, Definition 3.2.1; Takhtajan, Quantum field theories on algebraic curves I. Additive bosons,
arXiv:0812.0169
Convention: an infinite dimension counts as zero; for a function field of one variable it is finite. -/
noncomputable def genus : ℕ :=
  finrank k (H1 (localRing (k := k) (K := K)))

end Published3.FunctionField
