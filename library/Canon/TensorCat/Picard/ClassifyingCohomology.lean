/-
The cohomology of the classifying space of a categorical group.
-/
import Canon.TensorCat.Picard.CategoricalGroupNerve
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# The cohomology of the classifying space of a categorical group

The classifying space `BK` of a categorical group `K` is the realisation of its nerve, so that its
cohomology is that of the functions on the simplices of the nerve.

* `FurtherTheory.FourthInvariant.Cochain K A n`: the functions on `n`-simplices.
* `FurtherTheory.FourthInvariant.coboundary K A n`: their coboundary, the alternating sum over the
  faces.
* `FurtherTheory.FourthInvariant.classifyingCohomology K A n`: the cohomology `Hⁿ(BK, A)`, cocycles
  modulo coboundaries.
-/

namespace FurtherTheory.FourthInvariant

open CategoryTheory

universe v u t

variable (K : Type u) [Category.{v} K] [MonoidalCategory K] [IsCategoricalGroup K] (A : Type t)
  [AddCommGroup A]

open Simplicial in
/-- The `n`-cochains of the nerve of `K` with values in `A`. -/
abbrev Cochain (n : ℕ) : Type (max u v t) :=
  (classifyingSSet K) _⦋n⦌ → A

/-- The coboundary of a cochain: on a simplex, the alternating sum of its values on the faces. -/
def coboundary (n : ℕ) : Cochain K A n →+ Cochain K A (n + 1) :=
  AddMonoidHom.mk'
    (fun c x => ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • c ((classifyingSSet K).δ i x))
    fun c c' => funext fun x => by simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]

/-- The coboundaries of degree `n`; in degree zero there is only the zero cochain. -/
def coboundaries : (n : ℕ) → AddSubgroup (Cochain K A n)
  | 0 => ⊥
  | n + 1 => (coboundary K A n).range

/-- The cohomology `Hⁿ(BK, A)` of the classifying space of a categorical group `K` with trivial
coefficients in an abelian group `A`: cocycles of its classifying simplicial set, functions on
`n`-simplices killed by the alternating sum over faces, modulo coboundaries.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.26.
See more: Löh, Group Cohomology & Bounded Cohomology, 1.3
See more: egno-tensor-categories p.282
Convention: cohomology of the classifying space is computed by the cochains on the nerve; coefficients are trivial, the case of `k^×`. -/
def classifyingCohomology (n : ℕ) : Type (max u v t) :=
  (coboundary K A n).ker ⧸ (coboundaries K A n).addSubgroupOf (coboundary K A n).ker

namespace classifyingCohomology

variable {K A} {n : ℕ}

/-- Cohomology classes add as cocycles do. -/
instance : AddCommGroup (classifyingCohomology K A n) :=
  inferInstanceAs (AddCommGroup ((coboundary K A n).ker ⧸ _))

/-- The class of a cocycle. -/
def mk : (coboundary K A n).ker →+ classifyingCohomology K A n :=
  QuotientAddGroup.mk' _

end classifyingCohomology

end FurtherTheory.FourthInvariant
