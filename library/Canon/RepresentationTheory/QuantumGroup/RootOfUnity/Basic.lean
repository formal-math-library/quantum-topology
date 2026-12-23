import Canon.RepresentationTheory.QuantumGroup.HabiroLe.IntegralForm

noncomputable section

open TensorProduct

namespace QuantumGroup.DrinfeldJimbo

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (A P C : Matrix ι ι ℤ)

local notation "𝕧" => ratParam ℚ

def deConciniKacIntegralForm : Subring (DrinfeldJimbo ℚ A P C) :=
  Subring.closure ({algebraMap _ _ (𝕧 : RatFunc ℚ),
      algebraMap _ _ ((𝕧⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ)} ∪
    Set.range (fun i => (E i : DrinfeldJimbo ℚ A P C)) ∪
    Set.range (fun i => (F i : DrinfeldJimbo ℚ A P C)) ∪
    Set.range (fun i => (K (C i) : DrinfeldJimbo ℚ A P C)) ∪
    Set.range fun i => (K (-C i) : DrinfeldJimbo ℚ A P C))

end QuantumGroup.DrinfeldJimbo
