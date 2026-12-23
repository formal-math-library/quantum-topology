import Canon.Skein.Stated.BiangleTrace
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Complex.Basic

namespace BiangleTraceWideningModSeven

open Kauffman

/-- Over `ZMod 7` there are biangle trace parameters with `A = 2`, `α = 5`, `β = 4`
(`α² + β² = 41 = 6 = 2⁵ + 2` and `αβ = 20 = 6 = -2³` in `ZMod 7`; `A ≠ ±1`, `α ≠ β`), and the
state sum of formula (1) takes there the values: a cap stated `[-, +]` gives `α = 5`, and the small
circle (a cup, then a cap) gives `-A² - A⁻² = -4 - 2 = 1`, which is not `0`.
Catalogue: qt-def-state-sum-definition-of-tr-b-on-crossing-free-skeins. -/
theorem exists_parameters_zmod_seven :
    ∃ P : BiangleTraceParameters (ZMod 7), (P.A : ZMod 7) = 2 ∧ P.α = 5 ∧ P.β = 4 ∧
      biangleStateSum P [.cap 0] [-1, 1] [] = 5 ∧
      biangleStateSum P [.cup 0, .cap 0] [] [] = 1 := by
  have h1 : (1 : ℤˣ) ≠ -1 := by decide
  refine ⟨⟨⟨2, 4, by decide, by decide⟩, 5, 4, by decide, by decide⟩, rfl, rfl, rfl, ?_, ?_⟩
  · simp [biangleStateSum, BiangleSlab.transfer, BiangleTraceParameters.capMap,
      BiangleTraceParameters.capValue]
  · simp [biangleStateSum, BiangleSlab.transfer, BiangleTraceParameters.cupMap,
      BiangleTraceParameters.capMap, BiangleTraceParameters.capValue, Fintype.sum_prod_type, h1,
      h1.symm]
    decide

/-- The source's standing assumption fails of the ring of the instance above: there is no ring
homomorphism `ZMod 7 →+* ℂ` (it would send `7 = 0` to `7 ≠ 0`), so `A, α, β ∈ ZMod 7` are not
complex numbers under any ring map, and the trace is not `ℂ`-valued.
Catalogue: qt-def-state-sum-definition-of-tr-b-on-crossing-free-skeins. -/
theorem isEmpty_ringHom_zmod_seven_complex : IsEmpty (ZMod 7 →+* ℂ) := by
  refine ⟨fun f => ?_⟩
  have h := map_natCast f 7
  rw [ZMod.natCast_self, map_zero] at h
  norm_num at h

/-- The printed case: over `ℂ`, parameters with a given unit `A` and given `α`, `β` exist exactly
when `α`, `β`
satisfy Bonahon and Wong's two equations `α² + β² = A⁵ + A` and `αβ = -A³`.
Catalogue: qt-def-state-sum-definition-of-tr-b-on-crossing-free-skeins. -/
theorem exists_parameters_complex_iff (A : ℂˣ) (α β : ℂ) :
    (∃ P : BiangleTraceParameters ℂ, P.A = A ∧ P.α = α ∧ P.β = β) ↔
      α ^ 2 + β ^ 2 = (A : ℂ) ^ 5 + A ∧ α * β = -(A : ℂ) ^ 3 := by
  constructor
  · rintro ⟨P, rfl, rfl, rfl⟩
    exact ⟨P.sq_add_sq, P.mul_eq⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨⟨A, α, β, h₁, h₂⟩, rfl, rfl, rfl⟩

end BiangleTraceWideningModSeven
