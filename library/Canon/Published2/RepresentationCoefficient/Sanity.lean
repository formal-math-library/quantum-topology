import Canon.Lemmas.ClassicalLanglands.CurveField.FiniteRankTrace
import Canon.Lemmas.Links2.HeckeAction.Powers
import Canon.Published2.RepresentationCoefficient
import Mathlib.LinearAlgebra.PID

/-!
# Tests of the coefficients of a representation

The coefficient of an endomorphism of rank one is a matrix coefficient, and that of the identity of
a finite-dimensional representation is the character. The group acts on the two sides of an
endomorphism as it acts on the two sides of the argument of its coefficient.
-/

namespace Published2.RepresentationCoefficientSanity

open RepresentationCoefficient CurveField

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
  (ρ : Representation k G V)

/-- The endomorphism may also stand on the other side of the operator. -/
theorem coefficient_eq {u : Module.End k V} (hu : u.HasFiniteRange) :
    coefficient ρ u = ρ.coefficient u :=
  funext fun g => finiteRankTrace_comp_comm (ρ g) hu

/-- On a finite-dimensional space this is the trace of linear algebra. -/
theorem finiteRankTrace_eq_trace [FiniteDimensional k V] (T : Module.End k V) :
    T.finiteRankTrace = LinearMap.trace k V T :=
  LinearMap.trace_restrict_eq_of_forall_mem _ T fun x => T.mem_range_self x

/-- The coefficient of the identity is the character. -/
theorem coefficient_one [FiniteDimensional k V] (g : G) :
    coefficient ρ 1 g = LinearMap.trace k V (ρ g) :=
  finiteRankTrace_eq_trace (ρ g)

/-- The coefficient of an endomorphism of rank one is a matrix coefficient. -/
theorem coefficient_smulRight (l : Module.Dual k V) (v : V) (g : G) :
    coefficient ρ (l.smulRight v) g = l (ρ g v) := by
  have h : ρ g ∘ₗ l.smulRight v = LinearMap.toSpanSingleton k V (ρ g v) ∘ₗ l :=
    LinearMap.ext fun w => map_smul (ρ g) (l w) v
  have h' : l ∘ₗ LinearMap.toSpanSingleton k V (ρ g v) = l (ρ g v) • LinearMap.id :=
    LinearMap.ext_ring (by simp)
  rw [coefficient, h, finiteRankTrace_comp_comm _ LinearMap.HasFiniteRange.of_isNoetherian_rng,
    finiteRankTrace_eq_trace, h', map_smul, LinearMap.trace_id]
  simp

/-- The two actions of the group. -/
theorem coefficient_comp {u : Module.End k V} (hu : u.HasFiniteRange) (a b g : G) :
    coefficient ρ (ρ a ∘ₗ u ∘ₗ ρ b⁻¹) g = coefficient ρ u (b⁻¹ * g * a) := by
  have hu' : (ρ g ∘ₗ ρ a ∘ₗ u).HasFiniteRange := (hu.comp_left (ρ a)).comp_left (ρ g)
  refine (finiteRankTrace_comp_comm' hu' (ρ b⁻¹)).trans ?_
  rw [coefficient, map_mul, map_mul]
  rfl

/-- The number two is the value of the coefficient of the identity at the generator of the integers,
which doubles. -/
theorem coefficient_doubling :
    coefficient HeckeAction.doubling 1 (Multiplicative.ofAdd 1) = 2 := by
  rw [coefficient_one]
  change LinearMap.trace ℚ ℚ ((2 : ℚ) ^ (1 : ℤ) • (1 : Module.End ℚ ℚ)) = 2
  rw [map_smul, LinearMap.trace_one]
  simp

/-- The projection to one coordinate of a space of infinite dimension has the trace one. -/
theorem coefficient_trivial : coefficient (Representation.trivial ℚ (Multiplicative ℤ) (ℕ →₀ ℚ))
    ((Finsupp.lapply 0).smulRight (Finsupp.single 0 1)) 1 = 1 := by
  rw [coefficient_smulRight]
  simp

end Published2.RepresentationCoefficientSanity
