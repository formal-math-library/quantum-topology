import Canon.QHolonomic.RecursionIdeal
import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Data.Fintype.Card

/-!
# `q`-holonomic discrete functions

A discrete function `f : (ι → ℕ) → M` of `r` variables generates a cyclic module `A_r / I_f` over
the `q`-Weyl algebra `A_r`, where `I_f` is its recursion ideal. The subspaces `F_m` of operators
of total degree at most `m` filter this module, and `f` is `q`-holonomic when the rank of
`F_m / (F_m ∩ I_f)`, the image of `F_m` in `A_r / I_f`, grows at most like `m ^ r`. The scalars
form a domain, so that this rank is a dimension over the fraction field, and the parameter `q`
is generic: its powers are pairwise distinct, as those of the variable of `ℤ[q, q⁻¹]` are.

## Main definitions

* `QHolonomic.QWeylAlgebra.degreeLE q ι m`: the operators of total degree at most `m`.
* `QHolonomic.IsQHolonomic q f`: the function `f` is `q`-holonomic.
-/

namespace QHolonomic

variable {R : Type*} [CommRing R] {ι : Type*}

/-- The filtration step `F_m` of the `q`-Weyl algebra: the `R`-submodule spanned by the products
of at most `m` of the generators `Q i`, `E i`, that is, by the noncommutative polynomials of
total degree at most `m` in them. -/
noncomputable def QWeylAlgebra.degreeLE (q : R) (ι : Type*) (m : ℕ) :
    Submodule R (QWeylAlgebra R q ι) :=
  Submodule.span R {x | ∃ l : List (ι ⊕ ι), l.length ≤ m ∧
    x = (l.map (Sum.elim (QWeylAlgebra.Q q) (QWeylAlgebra.E q))).prod}

variable [Fintype ι] [DecidableEq ι] {M : Type*} [AddCommMonoid M] [Module R M]

/-- Let `R` be a domain and let `q : R` be generic, that is, let the powers `q ^ k`, `k : ℕ`, be
pairwise distinct (`q` is neither zero nor a root of unity). A discrete function
`f : (ι → ℕ) → M` of `r` variables (`r` the number of elements of `ι`) is `q`-holonomic when the
cyclic module `A_r / I_f` that it generates over the `q`-Weyl algebra has dimension at most `r`.
Here `I_f` is the recursion ideal of `f`, the module `A_r / I_f` is filtered by the images of the
submodules `F_m` of operators of total degree at most `m` (these images are the quotients
`F_m / (F_m ∩ I_f)`), and the condition is that for some constant `C` the rank over `R` of the
image of `F_m`, which for the domain `R` is its dimension over the fraction field of `R`, is at
most `C * (m + 1) ^ r` for every `m`. When `R` is not a domain or `q` is not generic no
function is called `q`-holonomic. The case of an indeterminate `q` is `R = ℤ[T;T⁻¹]` with `q = T 1`.

See more: garoufalidis-le-q-holonomic p.7
Convention: `d ≤ r`, with `d` the degree of the polynomial that gives the dimension of `F_m / (F_m ∩ I_f)` for large `m`, is stated as the bound `C * (m + 1) ^ r`, which says the same of such ranks; the source's `ℤ[q, q⁻¹]` is widened to a domain with a generic `q`, and outside it the predicate is false. -/
def IsQHolonomic (q : R) (f : (ι → ℕ) → M) : Prop :=
  IsDomain R ∧ Function.Injective (fun k : ℕ => q ^ k) ∧
    ∃ C : ℕ, ∀ m : ℕ,
      Module.rank R ↥(Submodule.map ((recursionIdeal q f).restrictScalars R).mkQ
        (QWeylAlgebra.degreeLE q ι m)) ≤ ((C * (m + 1) ^ Fintype.card ι : ℕ) : Cardinal)

end QHolonomic
