import Canon.FieldTheory.MaxCyclotomicReal
import Canon.NumberTheory.TotallyPositive
import Canon.TensorCat.GlobalDim
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The global dimension is a totally positive algebraic integer
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- **The global dimension is a totally positive cyclotomic integer** (Drinfeld, Gelaki,
Nikshych, Ostrik, §2.4.2). The global dimension of a fusion category over an algebraically
closed field `k` of characteristic zero lies in the real subfield `k_cyc^R` of the maximal
cyclotomic subfield of `k`, is an algebraic integer and is totally positive. It does not depend
on the isomorphisms `ψ` from the simple objects to their double duals used to compute the
squared norms: every choice gives the same sum.

Catalogue: qt-lem-global-dimension-is-a-totally-positive-algebraic-integer-ind
First proved or stated (we believe): Etingof, Nikshych, Ostrik (2005), On fusion categories. -/
theorem globalDim_mem_maxCyclotomicReal (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [RightRigidCategory C] [IsFusion k C] :
    globalDim k C ∈ maxCyclotomicReal k ∧ IsIntegral ℤ (globalDim k C) ∧
      IsTotallyPositiveB (globalDim k C) ∧
      ∀ ψ : ∀ a : SimpleClass C, a.out ≅ ((a.out)ᘁ)ᘁ,
        ∑ᶠ a : SimpleClass C, squaredNormOf k (ψ a) = globalDim k C := sorry

end TensorCat
