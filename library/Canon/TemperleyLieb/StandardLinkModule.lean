/-
The standard (cell) modules of the Temperley–Lieb algebra as the quotients of the link-number
filtration of the link module.
-/
import Canon.TemperleyLieb.LinkFiltration
import Mathlib.LinearAlgebra.Quotient.Defs

namespace TemperleyLiebB

universe u

variable (k : Type u) [CommRing k] (δ : k)

/-- The standard module, also called the cell module, `V_{n,p}` of the Temperley–Lieb algebra on
`n` strands with loop value `δ`, as a module over that algebra: the quotient `M_{n,p} / M_{n,p+1}`
of two consecutive steps of the link-number filtration of the link module. The cosets of the link
states with exactly `p` links form a basis; a diagram sends such a coset to the coset of the
glued link state, times `δ` for every closed loop, and this is zero as soon as the gluing closes
two defects into a further link.

See more: ridout-saint-aubin-temperley-lieb p.12
See more: ridout-saint-aubin-temperley-lieb p.4
See more: ridout-saint-aubin-temperley-lieb p.5
Convention: `p` is any natural number; for `2 * p > n`, beyond the source's range `0 ≤ p ≤ ⌊n/2⌋`, the module is zero. `M_{n,p}` is `linkFiltration`, which is zero for `p = ⌊n/2⌋ + 1` as the source puts it. `ℂ` and `β` are any commutative ring `k` and `δ` in it; `n = 0` is allowed. -/
noncomputable def standardLinkModule (n p : ℕ) : ModuleCat.{u} (TL k δ n) :=
  ModuleCat.of (TL k δ n)
    (↥(linkFiltration k δ n p) ⧸
      (linkFiltration k δ n (p + 1)).submoduleOf (linkFiltration k δ n p))

/-- The coset in `V_{n,p}` of an element of the step `M_{n,p}` of the filtration. -/
noncomputable def standardLinkModule.mk {n p : ℕ} (v : linkModule k δ n)
    (hv : v ∈ linkFiltration k δ n p) : standardLinkModule k δ n p :=
  Submodule.Quotient.mk ⟨v, hv⟩

end TemperleyLiebB
