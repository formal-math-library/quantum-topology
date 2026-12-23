/-
Local modules over a connected étale algebra in a non-degenerate category are non-degenerate.
-/
import Canon.Lemmas.TensorCat.Condensation.CenterFactorization
import Canon.Lemmas.TensorCat.RightModBridge.Equivalence
import Canon.TensorCat.Condensation.Statements

/-!
# Non-degeneracy of the category of local modules

The proof of `TensorCat.hasTrivialMugerCenter_localMod_of_isCondensable`.
-/

universe w v u

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]

/-- **Local modules over a connected étale algebra in a non-degenerate category form a
non-degenerate category.**

Route: the source quotes this from Böckenhauer–Evans–Kawahigashi and Kirillov–Ostrik. In
Davydov–Müger–Nikshych–Ostrik it is Corollary 3.30, which follows from Schauenburg's theorem on the
local modules in the centre, applied to an algebra of the second factor of `C ⊠ C^rev`. The proof
here takes another way, by Müger's factorization of the centre. Modules over a connected étale
algebra form a fusion category (`TensorCat.RightMod.isFusion_of_isCondensable`, through the tensor
equivalence with retracts of free modules over the algebra in the reverse category). The central
functor of `C` into the Drinfeld centre of that category is fully faithful
(`TensorCat.ProjMod.central_full`), so by Müger's factorization the centre is the Deligne product of
`C` and the centralizer of its image, and that centralizer is non-degenerate as the centre is
(`TensorCat.ProjMod.factorization_central`). The local modules with the reversed braiding are
that centralizer (`TensorCat.LocalMod.toCentralizer`). The factorization is applied to the
modules with the tensor product of the reverse category, where the existing comparison with
local modules lives; this changes neither of the properties asserted.

Departure: neither Schauenburg's theorem nor the proof of Kirillov and Ostrik is used. They show
that induction to local modules commutes with the S-matrix up to a factor, and that a category is
modular once the square of its S-matrix keeps the unit up to a non-zero factor; this needs a ribbon
category and an algebra with trivial twist, which the statement does not assume. -/
theorem hasTrivialMugerCenter_localMod_of_isCondensable_proved [IsFusion k C]
    (hC : HasTrivialMugerCenter C) (A : C) [MonObj A] [IsCommMonObj A]
    (hA : IsCondensable k A) :
    haveI := IsMultitensor.hasCoequalizers k C
    haveI : ∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
      IsMultitensor.preservesColimits_tensorLeft k
    haveI : ∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
      IsMultitensor.preservesColimits_tensorRight k
    IsFusion k (RightMod A) ∧ IsFusion k (LocalMod A) ∧ HasTrivialMugerCenter (LocalMod A) := by
  have := IsMultitensor.hasCoequalizers k C
  have : ∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
    IsMultitensor.preservesColimits_tensorLeft k
  have : ∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
    IsMultitensor.preservesColimits_tensorRight k
  exact ⟨RightMod.isFusion_of_isCondensable k A hA,
    LocalMod.isFusion_of_isNondegenerate k hC hA, LocalMod.hasTrivialMugerCenter k hC hA⟩

end TensorCat
