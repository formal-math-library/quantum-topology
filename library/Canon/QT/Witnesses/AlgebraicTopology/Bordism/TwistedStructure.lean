import Canon.AlgebraicTopology.Bordism.TwistedStructure
import Canon.AlgebraicTopology.Bordism.TwistedStructure.Sanity

namespace QT.Witnesses.AlgebraicTopology.Bordism.TwistedStructure

theorem gen_mul_gen_ne_one : TwistedStructureSanity.gen * TwistedStructureSanity.gen ≠ 1 :=
  TwistedStructureSanity.gen_order_four.1

end QT.Witnesses.AlgebraicTopology.Bordism.TwistedStructure
