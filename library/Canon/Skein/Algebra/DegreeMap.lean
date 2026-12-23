import Canon.Skein.Surface.DehnThurston


noncomputable section

open Set

structure DegreeMap (R M : Type*) [Semiring R] [AddMonoid M] where
  toFun : {x : R // x ≠ 0} → M
  map_mul' : ∀ (x y : {x : R // x ≠ 0}) (h : x.1 * y.1 ≠ 0),
    toFun ⟨x.1 * y.1, h⟩ = toFun x + toFun y
  sum_ne_zero' : ∀ s : Finset {x : R // x ≠ 0}, s.Nonempty → InjOn toFun s → ∑ x ∈ s, x.1 ≠ 0

def DehnThurston.infiniteSector (ι : Type*) : Set ((ι → ℝ) × (ι → ℝ)) :=
  {x | 0 ≤ x.1 ∧ ∀ i, x.1 i = 0 → 0 ≤ x.2 i}
