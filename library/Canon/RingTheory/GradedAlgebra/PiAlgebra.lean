import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Order.SupIndep
import Mathlib.RingTheory.Finiteness.Defs

/-!
# `π`-algebras

For a group `π` and a commutative ring `K`, a `π`-algebra over `K` is a `K`-algebra that is the
direct sum of finitely generated projective submodules `L_α`, `α ∈ π`, with
`L_α * L_β ⊆ L_{αβ}` and with its unit in `L_1`.
-/

universe u v w

/-- A `π`-algebra over a commutative ring `K`, also called a `π`-graded algebra, for a group
`π`: an associative `K`-algebra `L` with unit, together with `K`-submodules `L_α` of `L`, one
for each `α` in `π`, such that `L` is the direct sum of the `L_α`, every `L_α` is a finitely
generated projective `K`-module, `L_α * L_β ⊆ L_{αβ}` for all `α` and `β`, and the unit of `L`
lies in `L_1`, for `1` the neutral element of `π`.

See more: turaev-hqft-dimension-2-group-algebras p.14

Convention: that `L` is the direct sum of the `L_α` is stated as two conditions, the family `L_α` is independent and it spans `L`. -/
structure PiAlgebra (π : Type u) [Group π] (K : Type v) [CommRing K] where
  /-- The underlying algebra `L`. -/
  Carrier : Type w
  [ring : Ring Carrier]
  [algebra : Algebra K Carrier]
  /-- The summand `L_α` of degree `α`. -/
  piece : π → Submodule K Carrier
  independent : iSupIndep piece
  iSup_piece : ⨆ α, piece α = ⊤
  finite (α : π) : Module.Finite K (piece α)
  projective (α : π) : Module.Projective K (piece α)
  mul_mem {α β : π} {a b : Carrier} : a ∈ piece α → b ∈ piece β → a * b ∈ piece (α * β)
  one_mem : (1 : Carrier) ∈ piece 1

namespace PiAlgebra

variable {π : Type u} [Group π] {K : Type v} [CommRing K] (L : PiAlgebra.{u, v, w} π K)

instance instRingCarrier : Ring L.Carrier :=
  L.ring

instance instAlgebraCarrier : Algebra K L.Carrier :=
  L.algebra

instance instFinitePiece (α : π) : Module.Finite K (L.piece α) :=
  L.finite α

instance instProjectivePiece (α : π) : Module.Projective K (L.piece α) :=
  L.projective α

end PiAlgebra
