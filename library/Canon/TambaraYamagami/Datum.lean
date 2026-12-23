/-
The parameters of the Tambara–Yamagami categories: for a finite abelian group `A` and a field
`k`, a non-degenerate symmetric bicharacter `χ` of `A` with values in the units of `k`, and a
square root `τ` of `1 / |A|` in `k`.
-/
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Hom.Instances
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Cast.Defs

universe u v

namespace TambaraYamagami

/-- The parameters `(χ, τ)` of a Tambara–Yamagami category over a finite abelian group `A`:
a symmetric non-degenerate bicharacter `χ : A × A → kˣ` and a scalar `τ` with `τ² |A| = 1`.

See more: naidu-rowell-finiteness-property p.16 -/
structure Datum (k : Type v) [Field k] (A : Type u) [CommGroup A] [Fintype A] where
  /-- The bicharacter. -/
  χ : A →* A →* kˣ
  /-- The bicharacter is symmetric. -/
  symm : ∀ a b, χ a b = χ b a
  /-- The bicharacter is non-degenerate. -/
  nondegenerate : ∀ a, (∀ b, χ a b = 1) → a = 1
  /-- The scalar `τ`, a square root of `1 / |A|`. -/
  τ : k
  /-- `τ² |A| = 1`. -/
  tau_sq : τ ^ 2 * (Fintype.card A : k) = 1

end TambaraYamagami
