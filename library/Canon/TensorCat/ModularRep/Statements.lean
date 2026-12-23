import Canon.TensorCat.ModularRep
import Canon.TensorCat.ModularRepresentation
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups

/-!
# The congruence subgroup theorem for modular categories

The kernel of the projective modular representation of a modular category is a congruence
subgroup of `SL(2, ℤ)`, so that the image of the representation is finite, and over the complex
numbers its level is the order of the T-matrix.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory Matrix MatrixGroups

/-- The congruence subgroup theorem of Ng and Schauenburg with the level: for a modular
category over `ℂ`, the T-matrix, the diagonal matrix of the twists of the simple objects,
has finite order; writing `N` for this order, the kernel of the projective modular
representation contains the principal congruence subgroup `Γ(N)`, and it contains `Γ(n)` for
no positive `n < N`.

Convention: the representation sends `S` to the class of the matrix whose `(a, b)` entry is the invariant of the Hopf link coloured by `a^*` and `b`, as in Figure 8 of the source, and `T` to that of `diag (θ_a)`; for this pair `(S T)^3 = p⁺ S^2` (Bakalov-Kirillov, Theorem 3.1.7).

Catalogue: qt-thm-congruence-subgroup-theorem-for-modular-categories
First proved or stated (we believe): Ng, Schauenburg (2010), Congruence subgroups and generalized Frobenius-Schur indicators. -/
theorem gamma_le_ker_modularRep_and_level {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)] (θ : 𝟭 C ≅ 𝟭 C)
    (hC : IsModular ℂ θ) :
    IsOfFinOrder (twistMatrix ℂ θ) ∧
      CongruenceSubgroup.Gamma (orderOf (twistMatrix ℂ θ)) ≤ (modularRep ℂ θ).ker ∧
      ∀ n : ℕ, 0 < n → n < orderOf (twistMatrix ℂ θ) →
        ¬ CongruenceSubgroup.Gamma n ≤ (modularRep ℂ θ).ker :=
  sorry

/-- The congruence subgroup property: for a modular category over an algebraically closed
field of characteristic zero, the kernel of the projective modular representation is a
congruence subgroup of `SL(2, ℤ)`, that is, it contains a principal congruence subgroup
`Γ(n)` with `n ≠ 0`; in particular, the image of the representation is finite.

Convention: the representation sends `S` to the class of `(s_{a^*, b})` and `T` to that of `diag (θ_a)`, for which `(S T)^3 = p⁺ S^2` (Bakalov-Kirillov, Theorem 3.1.7); EGNO's pair `(s_{a, b})`, `diag (θ_a⁻¹)` gives its composite with conjugation by `diag (1, -1)`, which fixes every `Γ(n)`.

Catalogue: qt-thm-congruence-subgroup-property-ng-schauenburg-theorem
First proved or stated (we believe): Ng, Schauenburg (2010), Congruence subgroups and generalized Frobenius-Schur indicators. -/
theorem isCongruenceSubgroup_ker_modularRep {k : Type w} [Field k] [IsAlgClosed k]
    [CharZero k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)] (θ : 𝟭 C ≅ 𝟭 C)
    (hC : IsModular k θ) :
    CongruenceSubgroup.IsCongruenceSubgroup (modularRep k θ).ker ∧
      Finite (modularRep k θ).range :=
  sorry

end TensorCat
