import Mathlib.Data.Matrix.Mul
import Mathlib.Data.PNat.Defs

/-!
# The Injectivity Assumption on fixed data

Gross, Hacking, Keel and Kontsevich attach a scattering diagram to fixed data for which the map `p*`
from `N_uf` to `M°` is injective. Here the fixed data are given by the exchange matrix of a seed and
the multipliers.

## Main definition

* `Published3.Cluster.IsInjectiveExchangeMatrix d b`: the matrix `b` is the exchange matrix of such
  fixed data with the multipliers `d`.
-/

namespace Published3.Cluster

/-- The matrix `b`, with a row for every index and a column for every exchangeable one, is the
exchange matrix of a seed of **fixed data that satisfy the Injectivity Assumption**, with the
multipliers `d`. Its entries are `b i j = {e j, e i} * d i` for a skew-symmetric form on
`N = ℤ ^ ι`, which is integral on `N_uf × N°` and on `N × (N_uf ∩ N°)`, where `N°` has the basis
`d i • e i`; and the map `p*` from `N_uf = ℤ ^ ex` to `M°`, given by the columns of `b`, is
injective.

See more: ghkk-canonical-bases-cluster p.17
See more: ghkk-canonical-bases-cluster p.111
Convention: `b` is the transpose of the matrix `ε` of the source, restricted to the columns of exchangeable indices; the multipliers may have a common divisor, which changes `N°` and the form but no condition. -/
structure IsInjectiveExchangeMatrix {ι : Type*} {ex : Finset ι} (d : ι → ℕ+)
    (b : Matrix ι ex ℤ) : Prop where
  /-- The form is skew-symmetric: `{e j, e i} = b i j / d i` is minus `{e i, e j} = b j i / d j`. -/
  skew : ∀ i j : ex, (d j : ℕ) * b i j = -((d i : ℕ) * b j i)
  /-- The form is integral on `N × (N_uf ∩ N°)`: the values `{e i, d j • e j}` are integers. -/
  integral : ∀ (i : ι) (j : ex), ((d i : ℕ) : ℤ) ∣ (d j : ℕ) * b i j
  /-- The map `p*` is injective on `N_uf`. -/
  injective : Function.Injective b.mulVec

end Published3.Cluster
