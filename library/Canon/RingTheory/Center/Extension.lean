import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.LinearIndependent.Defs

universe u v

namespace Subring

variable {R : Type u} [Ring R]

/-- A ring `R` is a *central ring extension* of its subring `C` when `C` lies inside the centre
`Z(R) = Subring.center R`: every element of `C` commutes with every element of `R`. Such a `C`
is automatically a commutative ring, so commutativity of `C` is not a separate condition.
Neither `C ≠ Z(R)` nor `C ≠ R` is asked.

See more: frohman-kb-structure p.8 -/
def IsCentralExtension (C : Subring R) : Prop :=
  C ≤ Subring.center R

end Subring

namespace Algebra

variable (C : Type u) {R : Type v} [CommRing C] [Ring R] [Algebra C R]

/-- A finite set `B ⊂ R` is a *local basis* of `R` over `C` if there is `c ∈ C` whose powers
`S = {c^k}` do not contain `0` (that is, `c` is not nilpotent) and the images `r / 1` of the
elements of `B` form a basis of `R_c` over `C_c`: the family `r ↦ r / 1` indexed by the elements
of `B` is linearly independent over `C_c` and spans `R_c`. Here `C_c = S⁻¹C` is
`Localization (Submonoid.powers c)` and `R_c = S⁻¹R` is taken as the module
`LocalizedModule (Submonoid.powers c) R` over it; the ring structure of `R_c` is not used.

Regime: `C : Type u` is a commutative ring and `R : Type v` a ring with `[Algebra C R]`, which is
the central extension `C → R` (the structure map is central by `Algebra.commutes`). Universes:
`u` (for `C`) and `v` (for `R`) are independent. Only the existence of `c` is asserted.

Not claimed here (the source's standing hypotheses, left to the statements that use the notion):
that `R` is a free `C`-module; that `C → R` is injective (`C ⊂ R`). Also not claimed: that `B` is
linearly independent over `C` or spans `R` before localising; that `B` is nonempty (`∅` is a
local basis exactly when `R_c = 0` for some non-nilpotent `c`); that `c` is a non-zero-divisor.
Two elements of `B` with the same image in `R_c` make `B` fail: independence is asked of the
family indexed by `B`, not of the set of images. Over the zero ring `C` nothing is a local basis.

See more: Frohman–Kania-Bartoszynska, Definition 3.1.
Catalogue: qt-def-local-basis-of-a-central-ring-extension. -/
def IsLocalBasis (B : Finset R) : Prop :=
  ∃ c : C, (0 : C) ∉ Submonoid.powers c ∧
    LinearIndependent (Localization (Submonoid.powers c))
      (fun r : B => LocalizedModule.mk (r : R) (1 : Submonoid.powers c)) ∧
    Submodule.span (Localization (Submonoid.powers c))
      (Set.range fun r : B => LocalizedModule.mk (r : R) (1 : Submonoid.powers c)) = ⊤

end Algebra

namespace Submodule

variable {C : Type u} {R : Type v} [CommRing C] [AddCommGroup R] [Module C R]

/-- A submodule `V ⊆ R` *exhausts* the pairing `T` if every nonzero `r ∈ R` pairs nontrivially
with some `v ∈ V`, i.e. `T(v ⊗ r) ≠ 0` (the element of `V` in the first slot, as in the source).
Equivalently, the restriction of the first slot of `T` to `V` separates on the right:
`(T.domRestrict V).SeparatingRight`.

Regime: `C : Type u` is a commutative ring, `R : Type v` any `C`-module and
`T : LinearMap.BilinForm C R` a `C`-bilinear pairing `R ⊗_C R → C`. Universes: `u` (for `C`) and
`v` (for `R`) are independent.

Not claimed here: that `R` is a ring or a central extension of `C` (the source's setting; only
the module structure is read); that `T` is symmetric or nondegenerate (for symmetric `T` the slot
order is immaterial); that `V` is finitely generated. The source also says that a finite set `B`
exhausts `T` (Theorem 3.2); that is `(Submodule.span C B).Exhausts T`. `⊤` exhausts `T` exactly
when `T.SeparatingRight`, and on the zero module every submodule exhausts every pairing.

See more: Frohman–Kania-Bartoszynska, §3, p.9.
Catalogue: qt-def-submodule-exhausting-a-pairing. -/
def Exhausts (V : Submodule C R) (T : LinearMap.BilinForm C R) : Prop :=
  ∀ r : R, r ≠ 0 → ∃ v ∈ V, T v r ≠ 0

end Submodule
