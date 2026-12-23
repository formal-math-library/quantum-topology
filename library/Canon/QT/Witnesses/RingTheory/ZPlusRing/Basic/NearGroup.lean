import Canon.RingTheory.ZPlusRing.Basic
import Canon.RingTheory.ZPlusRing.Examples
import Canon.RingTheory.ZPlusRing.Examples.Sanity
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Defs

noncomputable section

namespace QT.Witnesses.RingTheory.ZPlusRing.Basic.NearGroup

abbrev CyclicTwoMul : Type := Multiplicative (ZMod 2)

def isingNGZPlusRing : ZPlusRing (Option CyclicTwoMul) (GroupRingExt CyclicTwoMul 0) :=
  (FusionRing.tambaraYamagami CyclicTwoMul).toZPlusRing

theorem isingNG_repr_V_mul_V_V :
    isingNGZPlusRing.basis.repr (isingNGZPlusRing.basis none * isingNGZPlusRing.basis none)
      none = 0 := by
  show (FusionRing.groupExt CyclicTwoMul 0).basis.repr
    ((FusionRing.groupExt CyclicTwoMul 0).basis none *
      (FusionRing.groupExt CyclicTwoMul 0).basis none) none = 0
  rw [ZPlusRingExamplesSanity.groupExt_X_mul_X CyclicTwoMul 0]
  simp

def repS3RulesZPlusRing : ZPlusRing (Option CyclicTwoMul) (GroupRingExt CyclicTwoMul 1) :=
  (FusionRing.groupExt CyclicTwoMul 1).toZPlusRing

theorem repS3Rules_repr_V_mul_V_chi :
    repS3RulesZPlusRing.basis.repr (repS3RulesZPlusRing.basis none * repS3RulesZPlusRing.basis none)
      (some (Multiplicative.ofAdd 1)) = 1 := by
  show (FusionRing.groupExt CyclicTwoMul 1).basis.repr
    ((FusionRing.groupExt CyclicTwoMul 1).basis none *
      (FusionRing.groupExt CyclicTwoMul 1).basis none) (some (Multiplicative.ofAdd 1)) = 1
  rw [ZPlusRingExamplesSanity.groupExt_X_mul_X CyclicTwoMul 1]
  classical
  simp [Finsupp.single_apply]

end QT.Witnesses.RingTheory.ZPlusRing.Basic.NearGroup

end
