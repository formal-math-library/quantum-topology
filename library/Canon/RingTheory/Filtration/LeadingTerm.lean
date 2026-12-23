import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Data.Finset.Max
import Mathlib.Data.Matrix.Mul
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs

universe u v w

open Matrix

section Filtration

variable {R : Type u} {A : Type v} [CommSemiring R] [Semiring A] [Algebra R A]

structure IsAlgebraFiltration (F : ℕ → Submodule R A) : Prop where
  le_succ : ∀ i, F i ≤ F (i + 1)
  exhaustive : ∀ x : A, ∃ i, x ∈ F i
  mul_le : ∀ j l, F j * F l ≤ F (j + l)

end Filtration

namespace Module.Basis

variable {ι : Type u} {R : Type v} {M : Type w} [Semiring R] [AddCommMonoid M] [Module R M]

noncomputable def support (b : Basis ι R M) (x : M) : Finset ι :=
  (b.repr x).support

variable [LinearOrder ι]

noncomputable def leadIndex (b : Basis ι R M) (x : M) : WithBot ι :=
  (b.support x).max

noncomputable def leadTerm (b : Basis ι R M) (x : M) : M :=
  if h : (b.support x).Nonempty then
    b.repr x ((b.support x).max' h) • b ((b.support x).max' h)
  else 0

def spanBelow (b : Basis ι R M) (α : ι) : Submodule R M :=
  Submodule.span R (b '' {β | β < α})

end Module.Basis

namespace AddSubmonoid

variable {G : Type u} [AddCommGroup G]

abbrev closureQuotient (A B : AddSubmonoid G) : Type u :=
  AddSubgroup.closure (A : Set G) ⧸
    (AddSubgroup.closure (B : Set G)).addSubgroupOf (AddSubgroup.closure (A : Set G))

end AddSubmonoid

section PiecewiseRationalLinear

variable {k l : ℕ}

def IsRationalLinear (f : (Fin k → ℝ) → Fin l → ℝ) : Prop :=
  ∃ A : Matrix (Fin l) (Fin k) ℚ, ∀ x, f x = (A.map ((↑) : ℚ → ℝ)) *ᵥ x

def IsPiecewiseRationalLinear (f : (Fin k → ℝ) → Fin l → ℝ) : Prop :=
  Continuous f ∧ ∃ H : Finset (Fin k → ℚ), 0 ∉ H ∧
    ∀ x ∈ {y : Fin k → ℝ | ∀ v ∈ H, (fun j => (v j : ℝ)) ⬝ᵥ y ≠ 0},
      ∃ g : (Fin k → ℝ) → Fin l → ℝ, IsRationalLinear g ∧
        Set.EqOn f g (connectedComponentIn {y | ∀ v ∈ H, (fun j => (v j : ℝ)) ⬝ᵥ y ≠ 0} x)

def IsPiecewiseRationalLinearOn (X : Set (Fin k → ℝ)) (h : X → Fin l → ℝ) : Prop :=
  ∃ f : (Fin k → ℝ) → Fin l → ℝ, IsPiecewiseRationalLinear f ∧ ∀ x : X, h x = f x

end PiecewiseRationalLinear
