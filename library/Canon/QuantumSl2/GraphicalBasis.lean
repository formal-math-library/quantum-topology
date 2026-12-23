/-
The graphical basis of the invariants of quantum `sl₂` in the even tensor powers of the
fundamental module.
-/
import Canon.QuantumSl2.Invariants
import Canon.Skein.Spider.TemperleyLieb

/-!
# The graphical basis of `Inv(n)`

Let `V` be the fundamental two-dimensional module of quantum `sl₂`, with basis `v₀`, `v₁`, and let
`Inv(n)` be the space of invariants of `V^{⊗2n}`.  The vector `v₁ ⊗ v₀ - q v₀ ⊗ v₁` spans the
invariants of `V ⊗ V`.  A crossingless matching `a` of the `2n` tensor factors gives the vector
`ψ_a` of `V^{⊗2n}` that carries a copy of this vector in the two factors joined by each arc of
`a`.

The basis of `V^{⊗m}` is indexed by the tuples `(x₀, (x₁, (⋯, (x_{m-1}, ()))))` of indices `0`,
`1` of the basis vectors `v₀`, `v₁` of the factors, the first factor first, and a vector of
`V^{⊗m}` is the function of its coordinates.

## Main definitions

* `QuantumSl2.tensorLetter q m s i`: the index `x_i` of the `i`-th factor of the basis vector `s`.
* `QuantumSl2.cupEntry q`: the coordinates of the vector `v₁ ⊗ v₀ - q v₀ ⊗ v₁` of `V ⊗ V`.
* `QuantumSl2.matchingVector q a`: for a crossingless matching `a` of `m` factors, the vector of
  `V^{⊗m}` that carries `v₁ ⊗ v₀ - q v₀ ⊗ v₁` along each arc.
* `QuantumSl2.graphicalBasis q n a`: the vector `ψ_a` of `V^{⊗2n}`.
-/

namespace QuantumSl2

universe u

variable {k : Type u} [Field k] (q : kˣ)

/-- The index `0` or `1` of the `i`-th tensor factor of a basis vector of the `m`-th tensor power
of the fundamental module, the factors being numbered from the left, from `0`. -/
def tensorLetter : ∀ m : ℕ, (BraidRep.tensorPow (stdModule q) m).ι → Fin m → Fin 2
  | 0, _ => Fin.elim0
  | m + 1, s => Fin.cons s.1 (tensorLetter m s.2)

/-- The coordinates of the vector `v₁ ⊗ v₀ - q v₀ ⊗ v₁` of the tensor square of the fundamental
module: `1` at `(1, 0)`, `-q` at `(0, 1)`, and `0` at `(0, 0)` and `(1, 1)`. -/
def cupEntry (x y : Fin 2) : k :=
  if x = 1 ∧ y = 0 then 1 else if x = 0 ∧ y = 1 then -(q : k) else 0

/-- The vector of the `m`-th tensor power of the fundamental module attached to a crossingless
matching `a` of the `m` factors: its coordinate at a basis vector is the product, over the arcs
`i < a i` of the matching, of the coordinate of `v₁ ⊗ v₀ - q v₀ ⊗ v₁` at the indices of the
factors `i` and `a i`. -/
def matchingVector {m : ℕ} (a : Spider.CrossinglessMatching m) :
    (BraidRep.tensorPow (stdModule q) m).ι → k := fun s =>
  ∏ i, if i < a.partner i then
    cupEntry q (tensorLetter q m s i) (tensorLetter q m s (a.partner i)) else 1

/-- The graphical basis of `Inv(n)`: the vector `ψ_a` of `V^{⊗2n}` attached to a crossingless
matching `a` of the `2n` tensor factors, numbered from the left.  It carries the invariant vector
`v₁ ⊗ v₀ - q v₀ ⊗ v₁` of `V ⊗ V` in the two factors joined by each arc of `a`: its coordinate at
a vector of the product basis is the product, over the arcs `i < a i`, of the coordinate of
`v₁ ⊗ v₀ - q v₀ ⊗ v₁` at the basis vectors of the factors `i` and `a i`.

See more: standard textbooks
Convention: the arcs carry `v₁ ⊗ v₀ - q v₀ ⊗ v₁`, the invariant of `V ⊗ V` for the coproduct `Δ E = E ⊗ K + 1 ⊗ E` of `Inv(n)`, so normalised that `v₁ ⊗ v₀` has coefficient `1`; any field and unit `q` are allowed, and the vectors form a basis when `q` is not a root of unity. -/
def graphicalBasis (n : ℕ) (a : Spider.CrossinglessMatching (2 * n)) :
    (BraidRep.tensorPow (stdModule q) (2 * n)).ι → k :=
  matchingVector q a

end QuantumSl2
