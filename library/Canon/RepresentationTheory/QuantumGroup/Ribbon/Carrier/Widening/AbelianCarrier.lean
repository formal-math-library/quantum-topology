import Canon.RepresentationTheory.QuantumGroup.Ribbon.Carrier
import Mathlib.Algebra.Lie.Semisimple.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Defs

noncomputable section

open PowerSeries

namespace UniversalEnvelopingAlgebra.AbelianCarrier

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Over `ℚ`, with `L = ℚ` under the commutator bracket, the `ℚ⟦h⟧`-algebra `U(L)⟦h⟧` of
`powerSeriesAlgebra` exists, `h` acts as the formal variable, `h • 1` has `1` as its coefficient
of `h`, so `h` does not act by `0`; and `L` is abelian, so it is not a simple Lie algebra, which
the source's standing assumption on `𝔤` demands.
See more: Le, Murakami, The universal Vassiliev–Kontsevich invariant for framed oriented links,
§10, p. 59 (the standing assumption that `𝔤` is simple) and p. 60 (pdf p. 21: the ribbon Hopf
algebra on the h-adic completion of Ug ⊗ C[[h]]).
Catalogue: qt-con-drinfeld-jimbo-quantum-group-as-a-ribbon-hopf-algebra. -/
theorem rat_carrier_not_isSimple :
    algebraMap (PowerSeries ℚ) (PowerSeries (UniversalEnvelopingAlgebra ℚ ℚ)) X = X ∧
      coeff 1 ((X : PowerSeries ℚ) • (1 : PowerSeries (UniversalEnvelopingAlgebra ℚ ℚ))) = 1 ∧
      (X : PowerSeries ℚ) • (1 : PowerSeries (UniversalEnvelopingAlgebra ℚ ℚ)) ≠ 0 ∧
      IsLieAbelian ℚ ∧ ¬ LieAlgebra.IsSimple ℚ ℚ := by
  have hX : algebraMap (PowerSeries ℚ) (PowerSeries (UniversalEnvelopingAlgebra ℚ ℚ)) X = X :=
    map_X _
  have h1 : coeff 1 ((X : PowerSeries ℚ) •
      (1 : PowerSeries (UniversalEnvelopingAlgebra ℚ ℚ))) = 1 := by
    rw [Algebra.smul_def, mul_one, hX, coeff_one_X]
  have hab : IsLieAbelian ℚ := ⟨fun x y => by rw [Ring.lie_def, mul_comm, sub_self]⟩
  refine ⟨hX, h1, fun h => ?_, hab, fun hs => hs.non_abelian hab⟩
  rw [h, map_zero] at h1
  have h2 := congrArg (lift ℚ (0 : ℚ →ₗ⁅ℚ⁆ ℚ)) h1
  rw [map_one, map_zero] at h2
  exact one_ne_zero h2.symm

/-- Over the field `ZMod 2`, with `L = ZMod 2` under the commutator bracket, the
`(ZMod 2)⟦h⟧`-algebra `U(L)⟦h⟧` of `powerSeriesAlgebra` exists, `h` acts as the formal variable,
and `h` does not act by `0`; and `ZMod 2` is not of characteristic `0` (the source's field is `ℂ`),
while `L` is abelian, so not simple.
See more: Le, Murakami, The universal Vassiliev–Kontsevich invariant for framed oriented links,
§10, p. 59 (the standing assumptions on the field and on `𝔤`) and p. 60 (pdf p. 21: the ribbon
Hopf algebra on the h-adic completion of Ug ⊗ C[[h]]).
Catalogue: qt-con-drinfeld-jimbo-quantum-group-as-a-ribbon-hopf-algebra. -/
theorem zmod_two_carrier_not_charZero :
    algebraMap (PowerSeries (ZMod 2))
        (PowerSeries (UniversalEnvelopingAlgebra (ZMod 2) (ZMod 2))) X = X ∧
      (X : PowerSeries (ZMod 2)) •
          (1 : PowerSeries (UniversalEnvelopingAlgebra (ZMod 2) (ZMod 2))) ≠ 0 ∧
      ¬ CharZero (ZMod 2) ∧ ¬ LieAlgebra.IsSimple (ZMod 2) (ZMod 2) := by
  have hX : algebraMap (PowerSeries (ZMod 2))
      (PowerSeries (UniversalEnvelopingAlgebra (ZMod 2) (ZMod 2))) X = X := map_X _
  have hab : IsLieAbelian (ZMod 2) := ⟨fun x y => by rw [Ring.lie_def, mul_comm, sub_self]⟩
  refine ⟨hX, fun h => ?_, fun hc => ?_, fun hs => hs.non_abelian hab⟩
  · have h1 := congrArg (coeff 1) h
    rw [Algebra.smul_def, mul_one, hX, coeff_one_X, map_zero] at h1
    have h2 := congrArg (lift (ZMod 2) (0 : ZMod 2 →ₗ⁅ZMod 2⁆ ZMod 2)) h1
    rw [map_one, map_zero] at h2
    exact one_ne_zero h2
  · have h2 : ((2 : ℕ) : ZMod 2) = 0 := ZMod.natCast_self 2
    exact two_ne_zero (Nat.cast_eq_zero.mp h2)

end UniversalEnvelopingAlgebra.AbelianCarrier
