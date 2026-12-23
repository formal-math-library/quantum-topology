import Canon.FrobeniusSchur.Indicator
import Canon.TensorCat.ModularRep
import Canon.TensorCat.ModularRepresentation
import Canon.TensorCat.TwistPivotal
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Linear lifts of the projective modular representation

A modular category over an algebraically closed field of characteristic zero, such as the
complex numbers, gives a projective representation of `SL(2, ℤ)` on the space with basis the
classes of simple objects.  The statement `TensorCat.lift_modularRep_congruence` is the theorem
of Ng and Schauenburg on the ordinary matrix representations that lift it: there are twelve of
them, the twists of one by the characters of `SL(2, ℤ)`, and each of them has finite image, the
order `n` of the image of `T = !![1, 1; 0, 1]` lies between the Frobenius–Schur exponent `N` and
`12 * N` for divisibility, the matrix entries are in the `n`-th cyclotomic field, and the kernel
is a congruence subgroup of level `n`.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory Matrix MatrixGroups

/-- Lifts of the modular representation are congruence representations.  Let `C` be a modular
category over an algebraically closed field `k` of characteristic zero, for instance `ℂ`, with
twist `θ`, and let `N` be its Frobenius–Schur exponent.  A lift is a homomorphism from `SL(2, ℤ)`
to the invertible matrices over `k` indexed by the classes of simple objects whose composite with
the projection to the projective general linear group is the projective modular representation
of `C`.  Lifts exist: there are exactly twelve.  For every lift `ρ`:

* the lifts are the products `χ ρ` of `ρ` with the homomorphisms `χ` from `SL(2, ℤ)` to the
  non-zero scalars;
* the image of `ρ` is finite;
* `ρ T` has finite order `n`, where `T = !![1, 1; 0, 1]`, and `N ∣ n` and `n ∣ 12 * N`;
* for every primitive `n`-th root of unity `ζ` in `k`, every entry of every matrix `ρ g` is in
  the subfield `ℚ(ζ)`;
* the kernel of `ρ` contains the principal congruence subgroup `Γ(n)`, and `n ≤ m` whenever
  `0 < m` and the kernel contains `Γ(m)`.

Convention: the Frobenius–Schur exponent is that of the pivotal structure `u ∘ θ` of the twist, whose traces are those of the ribbon structure; the representation sends `S` to the class of `(s_{a^*, b})` and `T` to that of `diag (θ_a)`, for which `(S T)^3 = p⁺ S^2` (Bakalov-Kirillov, Theorem 3.1.7).

Catalogue: qt-thm-lifts-of-the-modular-representation-have-finite-image-and-order-dividing-12n
First proved or stated (we believe): Ng, Schauenburg (2010), Congruence subgroups and generalized Frobenius-Schur indicators; Dong, Lin, Ng (2015), Congruence property in conformal field theory. -/
theorem lift_modularRep_congruence {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [BraidedCategory C] [RightRigidCategory C]
    [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)] (θ : 𝟭 C ≅ 𝟭 C)
    (hC : IsModular k θ) :
    letI : PivotalCategoryB C := twistPivotal θ hC.1.2.1
    Nat.card {ρ : SL(2, ℤ) →* GL (SimpleClass C) k //
      ProjGenLinGroup.mk.comp ρ = modularRep k θ} = 12 ∧
    ∀ ρ : SL(2, ℤ) →* GL (SimpleClass C) k, ProjGenLinGroup.mk.comp ρ = modularRep k θ →
      (∀ ρ' : SL(2, ℤ) →* GL (SimpleClass C) k, ProjGenLinGroup.mk.comp ρ' = modularRep k θ ↔
        ∃ χ : SL(2, ℤ) →* kˣ, ∀ g, ρ' g = χ g • ρ g) ∧
      Finite ρ.range ∧
      (IsOfFinOrder (ρ ModularGroup.T) ∧
        FrobeniusSchur.exponent k C ∣ orderOf (ρ ModularGroup.T) ∧
        orderOf (ρ ModularGroup.T) ∣ 12 * FrobeniusSchur.exponent k C) ∧
      (∀ ζ : k, IsPrimitiveRoot ζ (orderOf (ρ ModularGroup.T)) →
        ∀ (g : SL(2, ℤ)) (a b : SimpleClass C),
          (ρ g : Matrix (SimpleClass C) (SimpleClass C) k) a b ∈
            IntermediateField.adjoin ℚ {ζ}) ∧
      (CongruenceSubgroup.Gamma (orderOf (ρ ModularGroup.T)) ≤ ρ.ker ∧
        ∀ m : ℕ, 0 < m → CongruenceSubgroup.Gamma m ≤ ρ.ker →
          orderOf (ρ ModularGroup.T) ≤ m) :=
  sorry

end TensorCat
