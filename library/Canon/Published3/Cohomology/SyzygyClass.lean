/-
The syzygies of a module over an algebra, together with their extension classes.
-/
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass
import Mathlib.RingTheory.Finiteness.Defs

/-!
# Syzygy classes

An `n`-th syzygy of a module `X` is the module `Y` at the left end of an exact sequence
`0 → Y → P_{n-1} → ⋯ → P_0 → X → 0` with projective modules `P_i`.  The sequence has a class in
`Ext^n(X, Y)`, from which every other class of degree `n` of `X` is obtained by a map out of `Y`.

## Main definitions

* `Published3.IsSyzygyClass k ω`: the class `ω` of `Ext^n(X, Y)` is the class of such a sequence.
-/

noncomputable section

universe u v

open CategoryTheory Abelian
open scoped ModuleCat

namespace Published3

variable (k : Type v) [Field k] {A : Type u} [Ring A] [Algebra k A]

/-- A class `ω` in `Ext^n_A(X, Y)`, for modules `X` and `Y` over a `k`-algebra `A`, is a *syzygy
class* when it is the class of an exact sequence `0 → Y → P_{n-1} → ⋯ → P_0 → X → 0` in which the
`P_i` are projective `A`-modules of finite dimension over `k`.  Then `Y` is an `n`-th syzygy of `X`:
up to projective summands it is the value at `X` of the `n`-th power of Heller's operator `Ω`.

The class of the sequence is the Yoneda product of the classes of the short exact sequences of which
it is spliced; in degree `0` the sequence is an isomorphism `X ≅ Y`.

See more: standard textbooks
Convention: the projective modules need not be projective covers, so a syzygy of `X` is determined up to projective summands; the usual setting is that of a finite-dimensional algebra `A` and a module `X` of finite dimension. -/
inductive IsSyzygyClass {X : ModuleCat.{u} A} :
    ∀ {Y : ModuleCat.{u} A} {n : ℕ}, Ext X Y n → Prop
  /-- In degree `0`: the isomorphisms. -/
  | iso {Y : ModuleCat.{u} A} (e : X ≅ Y) : IsSyzygyClass (Ext.mk₀ e.hom)
  /-- A syzygy `Z` of `X` and an exact sequence `0 → Y → P → Z → 0` give a syzygy `Y` of one degree
  more. -/
  | splice {S : ShortComplex (ModuleCat.{u} A)} (hS : S.ShortExact) {n : ℕ} {ω : Ext X S.X₃ n}
      (hω : IsSyzygyClass ω) (projective : Projective S.X₂) (finite : Module.Finite k S.X₂) :
      IsSyzygyClass (ω.comp hS.extClass rfl)

end Published3

end
