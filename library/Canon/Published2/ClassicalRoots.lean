/-
The root systems of the classical types in coordinates.
-/
import Mathlib.Algebra.Group.Action.Units
import Mathlib.Algebra.Module.NatInt
import Mathlib.Data.Set.Lattice

/-!
# Root systems of the classical types in coordinates

The root systems of the types `A`, `B`, `C` and `D` are written by the vectors `e_1, …, e_n` of an
orthogonal frame: their roots are certain sums and differences of these vectors.  The definitions
below take a family of vectors `e : ι → M` of any additive group.

## Main definitions

* `Published2.ClassicalRoots.typeA e`: the vectors `e_i - e_j`.
* `Published2.ClassicalRoots.typeB e`: the vectors `±e_i ± e_j` and `±e_i`.
* `Published2.ClassicalRoots.typeC e`: the vectors `±e_i ± e_j` and `±2e_i`.
* `Published2.ClassicalRoots.typeD e`: the vectors `±e_i ± e_j`.
* `Published2.ClassicalRoots.simpleRootC e`: the simple roots `e_i - e_{i+1}` and `2e_n` of
  type `C`.
-/

namespace Published2.ClassicalRoots

variable {ι M : Type*} [AddCommGroup M]

/-- The **root system of type `A`** in a frame `e`: the vectors `e_i - e_j` with `i ≠ j`. For a
frame of `n + 1` vectors the type is `A_n`.

See more: kirillov-jr-lie-groups-lie-algebras p.124 -/
def typeA (e : ι → M) : Set M :=
  {x | ∃ i j, i ≠ j ∧ x = e i - e j}

/-- The **root system of type `D`** in a frame `e`: the vectors `±e_i ± e_j` with `i ≠ j`, where the
two signs are chosen independently. For a frame of `n` vectors the type is `D_n`.

See more: kirillov-jr-lie-groups-lie-algebras p.128 -/
def typeD (e : ι → M) : Set M :=
  {x | ∃ i j, i ≠ j ∧ ∃ s t : ℤˣ, x = s • e i + t • e j}

/-- The **root system of type `B`** in a frame `e`: the vectors `±e_i ± e_j` with `i ≠ j`, where the
two signs are chosen independently, and the vectors `±e_i`. For a frame of `n` vectors the type is
`B_n`.

See more: kirillov-jr-lie-groups-lie-algebras p.125 -/
def typeB (e : ι → M) : Set M :=
  typeD e ∪ {x | ∃ i, ∃ s : ℤˣ, x = s • e i}

/-- The **root system of type `C`** in a frame `e`: the vectors `±e_i ± e_j` with `i ≠ j`, where the
two signs are chosen independently, and the vectors `±2e_i`. For a frame of `n` vectors the type is
`C_n`.

See more: kirillov-jr-lie-groups-lie-algebras p.127 -/
def typeC (e : ι → M) : Set M :=
  typeD e ∪ {x | ∃ i, ∃ s : ℤˣ, x = s • (2 • e i)}

/-- The **simple roots of type `C`** in a frame `e` of `n` vectors: `e_i - e_{i+1}` for each `i`
but the last, and `2e_n` for the last one.

See more: kirillov-jr-lie-groups-lie-algebras p.127
Convention: the vectors of the frame are numbered from 0, so the last one is `e (n - 1)`. -/
def simpleRootC {n : ℕ} (e : Fin n → M) (i : Fin n) : M :=
  if h : (i : ℕ) + 1 < n then e i - e ⟨i + 1, h⟩ else 2 • e i

end Published2.ClassicalRoots
