import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Range
import Mathlib.Data.Multiset.AddSub

/-- A symbol `Λ = (λ₁, …, λ_{N+r} / μ₁, …, μ_N)` in the sense of Lusztig: a top row
`λ₁ < ⋯ < λ_{N+r}` and a bottom row `μ₁ < ⋯ < μ_N` of natural numbers. A strictly increasing
sequence of naturals is the same as a finite set of naturals, so each row is a `Finset ℕ`; the
lengths and congruences that cut out the symbols of a given shape are imposed by
`LusztigSymbol.fibre`. (This is the carrier of the symbol set `SyN_{a,b;n}` of §22.7.)
See more: Lusztig, *Hecke algebras with unequal parameters*, §22.8.
Catalogue: rt-con-bijection-between-symbol-fibres-multiset-complement. -/
@[ext]
structure LusztigSymbol where
  /-- The top row `λ₁ < ⋯ < λ_{N+r}` (entries `≡ b' mod a`). -/
  top : Finset ℕ
  /-- The bottom row `μ₁ < ⋯ < μ_N` (entries divisible by `a`). -/
  bottom : Finset ℕ

namespace LusztigSymbol

/-- The reflection `z ↦ at + b' - z` (with `b' = b % a`) which exchanges the two rows
`{0, a, …, ta}` and `{b', a + b', …, ta + b'}` of the box of §22.8.
See more: Lusztig, *Hecke algebras with unequal parameters*, §22.8.
Catalogue: rt-con-complement-multiset-z-mn-b-n. -/
def reflect (a b t z : ℕ) : ℕ := a * t + b % a - z

/-- The row `{0, a, 2a, …, ta}` of the box of §22.8 (the entries divisible by `a`).
See more: Lusztig, *Hecke algebras with unequal parameters*, §22.8.
Catalogue: rt-con-complement-multiset-z-mn-b-n. -/
def lowerRow (a t : ℕ) : Finset ℕ := (Finset.range (t + 1)).image (a * ·)

/-- The row `{b', a + b', …, ta + b'}` of the box of §22.8 (the entries `≡ b' mod a`), where
`b' = b % a`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §22.8.
Catalogue: rt-con-complement-multiset-z-mn-b-n. -/
def upperRow (a b t : ℕ) : Finset ℕ := (Finset.range (t + 1)).image (fun i ↦ a * i + b % a)

/-- The complement `Z̃‾` of a multiset `Z̃ = {z̃₁ ≤ ⋯ ≤ z̃_{2N+r}}`: the multiset
`{0, a, …, ta, b', a + b', …, ta + b'}` (a multiset sum, so each entry is doubled when `b' = 0`)
minus the multiset `{at + b' - z̃₁, …, at + b' - z̃_{2N+r}}`. For `Z̃ ∈ MN_{a,b;n}` with
`Z̃ ≤` the box it lies in `M^{t+1-N-r}_{a,b}`; outside that condition the value is junk.
See more: Lusztig, *Hecke algebras with unequal parameters*, §22.8.
Catalogue: rt-con-complement-multiset-z-mn-b-n. -/
def complementMultiset (a b t : ℕ) (Z : Multiset ℕ) : Multiset ℕ :=
  (lowerRow a t).val + (upperRow a b t).val - Z.map (reflect a b t)

/-- The map `π_N`: the entries of the symbol `Λ` arranged in a single row, i.e. the multiset
sum of its two rows (an entry lying in both rows appears twice).
See more: Lusztig, *Hecke algebras with unequal parameters*, §22.8.
Catalogue: rt-con-bijection-between-symbol-fibres-multiset-complement. -/
def toMultiset (Λ : LusztigSymbol) : Multiset ℕ := Λ.top.val + Λ.bottom.val

/-- The fibre `π_N⁻¹(Z̃)`: the symbols `Λ` with `N + r` top entries, all `≡ b' mod a`, and `N`
bottom entries, all divisible by `a` (`r = b / a`, `b' = b % a`), whose entries arranged in a
single row form `Z̃`. For `Z̃ ∈ MN_{a,b;n}` the sum condition defining `SyN_{a,b;n}` holds
automatically on this set.
See more: Lusztig, *Hecke algebras with unequal parameters*, §22.8.
Catalogue: rt-con-bijection-between-symbol-fibres-multiset-complement. -/
def fibre (a b N : ℕ) (Z : Multiset ℕ) : Set LusztigSymbol :=
  {Λ | Λ.top.card = N + b / a ∧ Λ.bottom.card = N ∧ (∀ x ∈ Λ.top, x % a = b % a) ∧
    (∀ y ∈ Λ.bottom, y % a = 0) ∧ Λ.toMultiset = Z}

/-- The symbol `Λ‾` attached to `Λ = (λ₁, …, λ_{N+r} / μ₁, …, μ_N)` and `t`: its top row is
`{b', a + b', …, ta + b'}` minus `{at + b' - μ₁, …, at + b' - μ_N}` and its bottom row is
`{0, a, …, ta}` minus `{at + b' - λ₁, …, at + b' - λ_{N+r}}`. The map `Λ ↦ Λ‾` is Lusztig's
bijection `π_N⁻¹(Z̃) ≅ π_{t+1-N-r}⁻¹(Z̃‾)` (see `fibre`, `complementMultiset`).
See more: Lusztig, *Hecke algebras with unequal parameters*, §22.8.
Catalogue: rt-con-bijection-between-symbol-fibres-multiset-complement. -/
def complement (a b t : ℕ) (Λ : LusztigSymbol) : LusztigSymbol where
  top := upperRow a b t \ Λ.bottom.image (reflect a b t)
  bottom := lowerRow a t \ Λ.top.image (reflect a b t)

end LusztigSymbol
