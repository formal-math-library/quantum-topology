import Canon.RepresentationTheory.GroupAlgebra.Wedderburn
import Mathlib.Algebra.Group.Conj
import Mathlib.GroupTheory.Index
import Mathlib.RingTheory.TensorProduct.Basic

noncomputable section

open scoped TensorProduct

universe u v w x

/-- For an algebra `A` over a commutative ring `R`, an `A`-module `U` and a commutative
`R`-algebra `R'` (that is, a ring homomorphism `R → R'`), the module `V = R' ⊗_R U` obtained from
`U` by extending scalars from `R` to `R'`. It is an `R'`-module and an `R' ⊗_R A`-module in the
evident way, `(r ⊗ a) • (s ⊗ u) = r s ⊗ a • u`. The map `R → R'` need not be injective.
This is a type synonym for `R' ⊗[R] U`, so as not to put a second action on Mathlib's tensor
product (when `U = A` it would clash with the multiplication of `R' ⊗_R A`).
See more: webb-finite-group-rep-theory, §9.1, unnumbered, p. 141.
Catalogue: rt-def-extension-scalars. -/
def BaseChangeModule (R : Type u) (_A : Type v) (R' : Type w) (U : Type x) [CommRing R]
    [CommRing R'] [Algebra R R'] [AddCommGroup U] [Module R U] : Type (max w x) :=
  R' ⊗[R] U

namespace BaseChangeModule

variable (R : Type u) (A : Type v) (R' : Type w) (U : Type x) [CommRing R] [Ring A] [Algebra R A]
  [CommRing R'] [Algebra R R'] [AddCommGroup U] [Module R U] [Module A U] [IsScalarTower R A U]

/-- The additive group of the extension of scalars `R' ⊗_R U` is that of the tensor product.
See more: webb-finite-group-rep-theory, §9.1, unnumbered, p. 141.
Catalogue: rt-def-extension-scalars. -/
instance : AddCommGroup (BaseChangeModule R A R' U) :=
  inferInstanceAs (AddCommGroup (R' ⊗[R] U))

/-- `R'` acts on the extension of scalars `R' ⊗_R U` through the first tensor factor.
See more: webb-finite-group-rep-theory, §9.1, unnumbered, p. 141.
Catalogue: rt-def-extension-scalars. -/
instance : Module R' (BaseChangeModule R A R' U) :=
  inferInstanceAs (Module R' (R' ⊗[R] U))

/-- The `R' ⊗_R A`-module structure on `R' ⊗_R U`: `r ⊗ a` acts by `r • (1 ⊗ (a • ·))`, the
`R'`-linear extension of the action of `A` on `U`.
See more: webb-finite-group-rep-theory, §9.1, unnumbered, p. 141.
Catalogue: rt-def-extension-scalars. -/
instance : Module (R' ⊗[R] A) (BaseChangeModule R A R' U) :=
  Module.compHom (R' ⊗[R] U)
    (AlgHom.liftEquiv R R' A (Module.End R' (R' ⊗[R] U))
      ((Module.End.baseChangeHom R R' U).comp (Algebra.lsmul R R U))).toRingHom

end BaseChangeModule

namespace RingHom

variable {A : Type u} {B : Type v} [Ring A] [Ring B]

/-- Induction along a homomorphism `f : A →+* B` of unital rings, not necessarily commutative:
for an `A`-module `V`, the `B`-module `B ⊗_A V`, where `B` is a right `A`-module through `f` and `B`
acts on the left factor. It is the quotient of `B ⊗[ℤ] V` by the `B`-submodule spanned by the
balancing relations `f(a) ⊗ v - 1 ⊗ a • v` (left multiples of these give `b f(a) ⊗ v - b ⊗ a • v`).
See more: webb-finite-group-rep-theory, §4.3, p. 58, prose.
Catalogue: rt-con-induction-restriction-along-general-ring-homomorphism. -/
abbrev InducedModule (f : A →+* B) (V : Type w) [AddCommGroup V] [Module A V] : Type (max v w) :=
  (B ⊗[ℤ] V) ⧸ Submodule.span B
    (Set.range fun p : A × V => f p.1 ⊗ₜ[ℤ] p.2 - (1 : B) ⊗ₜ[ℤ] (p.1 • p.2))

end RingHom

namespace ConjClasses

variable {G : Type u} [Group G] (k : Type v) [CommRing k] (H : Subgroup G)

/-- Restriction of class functions `↓G_H : k^{cc(G)} → k^{cc(H)}`, `ψ ↦ ψ ∘ ι` where
`ι : cc(H) → cc(G)` sends the `H`-conjugacy class of `h` to the `G`-conjugacy class of `h`. On
characters it is restriction of representations. (Class functions are functions on the set of
conjugacy classes.)
See more: webb-finite-group-rep-theory, p. 61, prose.
Catalogue: rt-con-induction-restriction-linear-maps-class-functions. -/
def resClassFun : (ConjClasses G → k) →ₗ[k] (ConjClasses H → k) :=
  LinearMap.funLeft k k (ConjClasses.map H.subtype)

open scoped Classical in
/-- Induction of class functions `↑G_H : k^{cc(H)} → k^{cc(G)}` for a subgroup `H` of finite index,
by the transversal formula `ψ↑G_H(g) = Σ_{xH ∈ G/H} ψ̇(x⁻¹ g x)`, where `ψ̇` is `ψ` on `H` and `0`
off `H`. The summand does not depend on the coset representative `x` nor on the representative `g`
of its class. When `|H|` is invertible in `k` this equals `(1/|H|) Σ_{x ∈ G} ψ̇(x⁻¹ g x)`; on
characters it is induction of representations.
See more: webb-finite-group-rep-theory, p. 61, prose.
Catalogue: rt-con-induction-restriction-linear-maps-class-functions. -/
def indClassFun [H.FiniteIndex] : (ConjClasses H → k) →ₗ[k] (ConjClasses G → k) :=
  haveI := Fintype.ofFinite (G ⧸ H)
  LinearMap.pi fun c : ConjClasses G => ∑ q : G ⧸ H,
    if h : (Quotient.out q)⁻¹ * Quotient.out c * Quotient.out q ∈ H then
      LinearMap.proj (ConjClasses.mk (⟨_, h⟩ : H))
    else 0

end ConjClasses
