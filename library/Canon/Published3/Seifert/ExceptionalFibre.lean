/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Published3.Seifert.EulerNumber
import Mathlib.Data.ZMod.Basic

/-!
# Exceptional fibres and their invariants

An exceptional fibre of a Seifert fibred space has Seifert invariants `(α, β)`: a regular fibre near
it runs `α` times along it.  In the fundamental group the exceptional fibre is a root of the regular
fibre.  The Euler number of the fibration, which depends on these invariants, can be read modulo the
numbers that are prime to all `α`.

## Main definitions

* `Published3.Seifert.IsExceptionalFibre α β a h c`: the element `c` represents the exceptional
  fibre.
* `Published3.Seifert.eulerNumberMod N I`: the Euler number modulo `N`.
-/

namespace Published3.Seifert

/-- The element `c` of the fundamental group of a Seifert fibred space represents the **exceptional
fibre** with the Seifert invariants `(α, β)`, run through once.  The elements `a` and `h` are the
loop of the base round the cone point of this fibre and the regular fibre; in the standard
presentation `a ^ α * h ^ β = 1`.  They lie in the infinite cyclic group of a fibred solid torus,
and `c` is its generator with `c ^ α = h` and `c ^ (-β) = a`.

See more: standard textbooks
Convention: the relation of the cone point is a^α h^β = 1; stated for elements of any group. -/
def IsExceptionalFibre {G : Type*} [Group G] (α : ℕ) (β : ℤ) (a h c : G) : Prop :=
  c ^ α = h ∧ c ^ (-β) = a

/-- The **Euler number modulo `N`** of a closed Seifert fibred space with the invariants `I`: its
rational Euler number, read in `ℤ/N`.

See more: wilkes-profinite-rigidity-seifert p.24
Convention: the source has the Euler number as a rational number; here it is read as an element of ℤ/N, where N is prime to its denominator, otherwise it has no meaning there. -/
def eulerNumberMod (N : ℕ) (I : Manifold3.SeifertSymbol) : ZMod N :=
  (symbolEulerNumber I).num * ((symbolEulerNumber I).den : ZMod N)⁻¹

end Published3.Seifert
