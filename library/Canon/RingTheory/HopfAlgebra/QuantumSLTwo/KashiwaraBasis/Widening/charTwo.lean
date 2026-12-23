import Canon.RingTheory.HopfAlgebra.QuantumSLTwo.KashiwaraBasis
import Mathlib.Data.ZMod.Defs

namespace QuantumSLTwo

/-- The source's standing ring is refuted at the probe's ring: `2 = 0` in `ZMod 2`. -/
example : (2 : ZMod 2) = 0 := rfl

/-- At `k = ZMod 2`, `q = 1`, a ring outside the print's, `1` and `d` lie in `kashiwaraBasis`. -/
example : (1 : QuantumSLTwo (ZMod 2) 1) ∈ kashiwaraBasis (ZMod 2) 1 ∧
    (gen 1 1 : QuantumSLTwo (ZMod 2) 1) ∈ kashiwaraBasis (ZMod 2) 1 :=
  ⟨Or.inl ⟨0, 0, 0, by simp⟩, Or.inr ⟨0, 1, 0, Nat.one_pos, by simp⟩⟩

end QuantumSLTwo
