import Canon.Topology.Knot.Braid.Garside
import Canon.Topology.Knot.Braid.BandGenerator

namespace BraidGroup

theorem bandGarsideLE_one_iff (n : ℕ) (W : BraidGroup n) :
    (Submonoid.closure (Set.range (bandGenerator (n := n)))).GarsideLE 1 W ↔
      W ∈ Submonoid.closure (Set.range (bandGenerator (n := n))) := by
  constructor
  · rintro ⟨p₁, h₁, p₂, h₂, rfl⟩
    rw [mul_one]
    exact mul_mem h₁ h₂
  · intro h
    exact ⟨W, h, 1, one_mem _, by rw [mul_one, mul_one]⟩

end BraidGroup
