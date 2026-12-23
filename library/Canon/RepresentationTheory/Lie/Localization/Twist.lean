import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Ring.Opposite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.PicardGroup

noncomputable section

open scoped TensorProduct

universe u v w

namespace DModule

variable (A : Type u) [CommRing A] (Λ : Type v) [Ring Λ] [Module A Λ] [SMulCommClass A Λ Λ]
  (L : Type w) [AddCommGroup L] [Module A L]

/-- The left `D`-module `D ⊗_{O_X} L^∨` (`D = Λ` a right `O_X`-module by right multiplication,
`L^∨ = Hom_{O_X}(L, O_X)`); for `L = O(µ)` this is `D ⊗_{O_X} O(-µ)`, and it is the `D`-dual of
the right `D`-module `L ⊗_{O_X} D` whose local endomorphisms define the twist `D^L`.
See more: milicic-localization-book, §2, unnumbered (p. 21, prose).
Catalogue: rt-con-twist-v-d-module-o. -/
abbrev twistInduced : Type (max v u w) := Λ ⊗[A] Module.Dual A L

/-- The twist `D^L` of `D` by `L` on the chart, `End_D(D ⊗_{O_X} L^∨)ᵒᵖ ≅ End_{D^op}(L ⊗ D)`, as
Mathlib's `DomMulAct` of the endomorphism ring, acting on Hom's out of `D ⊗ L^∨` by
precomposition; for `D = D_λ`, `L = O(µ)` it is `D_{λ+µ}`.
See more: milicic-localization-book, §2, unnumbered (p. 21, prose).
Catalogue: rt-con-twist-v-d-module-o. -/
abbrev TwistAlgebra : Type (max v u w) := (Module.End Λ (twistInduced A Λ L))ᵈᵐᵃ

/-- The structure map `i^L : O_X → D^L`, `a ↦ (x ⊗ φ ↦ x ⊗ aφ = x a ⊗ φ)`: `O_X` acts on
`D ⊗_{O_X} L^∨` through `L^∨`, commuting with the left `D`-action; it is a ring map into the
opposite ring as `O_X` is commutative.
See more: milicic-localization-book, §2, unnumbered (p. 21, prose).
Catalogue: rt-con-twist-v-d-module-o. -/
def twistStructureMap : A →+* TwistAlgebra A Λ L :=
  (Module.toModuleEnd Λ (twistInduced A Λ L)).toOpposite fun a b => by
    rw [Commute, SemiconjBy, ← map_mul, ← map_mul, mul_comm]

variable (V : Type*) [AddCommGroup V] [Module Λ V]

/-- The twist `V(µ) = V ⊗_{O_X} O(µ)` of a `D_λ`-module `V` by `L = O(µ)`, realised as
`Hom_{D_λ}(D_λ ⊗_{O_X} O(µ)^∨, V) = Hom_{O_X}(O(µ)^∨, V)` (`= O(µ) ⊗_{O_X} V` for `O(µ)`
invertible), a module over `D_λ^{O(µ)} = D_{λ+µ}` (`TwistAlgebra`) by precomposition.
See more: milicic-localization-book, §2, unnumbered (p. 21, prose).
Catalogue: rt-con-twist-v-d-module-o. -/
abbrev twist [Module.Invertible A L] : Type _ := twistInduced A Λ L →ₗ[Λ] V

/-- The twist `V(µ)` is a `D_λ^{O(µ)}`-module (precomposition; Mathlib's `DomMulAct` action).
See more: milicic-localization-book, §2, unnumbered (p. 21, prose).
Catalogue: rt-con-twist-v-d-module-o. -/
instance [Module.Invertible A L] : Module (TwistAlgebra A Λ L) (twist A Λ L V) := inferInstance

/-- The `O_X`-module structure of `V(µ)`: `a` acts through `i^L(a) ∈ D_λ^{O(µ)}`.
See more: milicic-localization-book, §2, unnumbered (p. 21, prose).
Catalogue: rt-con-twist-v-d-module-o. -/
instance [Module.Invertible A L] : Module A (twist A Λ L V) :=
  Module.compHom _ (twistStructureMap A Λ L)

end DModule

namespace Algebra

variable (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B]

/-- The relative canonical module (top-degree relative forms) `Ω_{Z|X}` of
`p : Z = Spec B → X = Spec A`: the top exterior power `⋀^d Ω[B⁄A]`, `d` the rank of the relative
differentials (`d = ℓ(w)` for `p_1 : Z_w → X`).
See more: milicic-localization-book, §3, unnumbered (p. 48, prose after Lemma 3.2).
Catalogue: rt-con-relative-line-bundle-tw-zw. -/
abbrev relativeTopForms : Type v := ⋀[B]^(Module.finrank B Ω[B⁄A]) Ω[B⁄A]

/-- The relative line bundle `T_w = Ω_{Z_w|X}^{-1}` of `p_1 : Z_w → X` on the chart
`Spec B → Spec A`: the `O_{Z_w}`-dual of the top-degree relative differential forms, i.e. the top
exterior power of the relative tangent bundle, `p_1^*(O(ρ - wρ))` by the tangent computation.
See more: milicic-localization-book, §3, unnumbered (p. 48, prose after Lemma 3.2).
Catalogue: rt-con-relative-line-bundle-tw-zw. -/
abbrev relativeAnticanonical : Type v := Module.Dual B (relativeTopForms A B)

end Algebra
