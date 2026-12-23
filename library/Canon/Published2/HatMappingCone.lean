/-
The hat homology of the mapping cones of the surgery formulas.
-/
import Canon.KnotFloer.MappingCone
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.LinearAlgebra.Quotient.Defs

/-!
# The hat version of the surgery mapping cone

The hat version of a plus complex is the kernel of the variable `U`.  For the mapping cone `X⁺` of the
surgery formula of a knot it is the mapping cone of the map from the sum of the complexes
`Âₛ = C{max (i, j - s) = 0}` to the sum of copies of `B̂ = C{i = 0}`, whose homology is the hat
Heegaard Floer homology of the surgery.

## Main definitions

* `Published2.HatMappingCone.chains C s step k`: the chains of degree `k` of the hat mapping cone.
* `Published2.HatMappingCone.homology C e s step k`: its homology in degree `k`.
-/

namespace Published2.HatMappingCone

open KnotFloer

set_option maxSynthPendingDepth 3

variable {G : Type*} (C : KnotComplex G)

/-- The chains of degree `k` of the **hat mapping cone** of a knot complex `C`: the combinations of
elements of degree `k` of the basis of the mapping cone of `D : ⊕ₙ (n, A⁺_{s n}) → ⊕ₙ (n, B⁺)` which
multiplication by `U` sends to zero.

See more: ozsvath-szabo-knot-floer-rational-surgeries p.41
See more: ozsvath-szabo-knot-floer-rational-surgeries p.22 -/
noncomputable def chains (s : ℤ → ℤ) (step k : ℤ) : Submodule (ZMod 2) (ConeBasis C s →₀ ZMod 2) :=
  LinearMap.ker (coneU C s) ⊓
    Finsupp.supported (ZMod 2) (ZMod 2) {b | coneGrading C s step b = k}

/-- The **hat homology of the mapping cone** of a knot complex `C` in degree `k`: the cycles of degree `k`
of the hat mapping cone modulo the boundaries of its chains of degree `k + 1`.  For `p ≠ 0`, with
`s n = ⌊(i + p n) / q⌋` and `step = 1`, it is up to a shift of the degree the hat Heegaard Floer homology in the
structure `i` of the `p / q`-surgery on the knot.

See more: ozsvath-szabo-knot-floer-rational-surgeries p.41
See more: ozsvath-szabo-knot-floer-rational-surgeries p.10
Convention: coefficients in the field with two elements; the grading is relative, normalised as `KnotFloer.coneGrading`; the flip equivalence in the maps `h` is an argument; meant for `step ≠ 0`, as else the maps `h` need not lower the degree by one. -/
noncomputable def homology (e : FlipEquivalence C) (s : ℤ → ℤ) (step k : ℤ) : ModuleCat (ZMod 2) :=
  ModuleCat.of (ZMod 2) (↥(chains C s step k ⊓ LinearMap.ker (coneDifferential C e s step)) ⧸
    ((chains C s step (k + 1)).map (coneDifferential C e s step)).submoduleOf
      (chains C s step k ⊓ LinearMap.ker (coneDifferential C e s step)))

end Published2.HatMappingCone
