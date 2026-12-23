import Canon.RepresentationTheory.Springer.Exotic.Grading
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
import Mathlib.RingTheory.SimpleModule.Basic

universe u

open CategoryTheory Limits

open scoped TensorProduct

namespace Ideal

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (p : Ideal R) [p.IsPrime]

/-- The grading of the fibre `κ(p) ⊗[R] A` induced by a grading `𝒜` of `A` (for `A = A⁰` the
grading by the weights of `Gm ⊆ C̃`, whose action fixes `e`): the degree-`n` part is the
`κ(p)`-span of the image `1 ⊗ 𝒜 n` of the degree-`n` part of `A`. The pieces `𝒜 n` are additive
subgroups only, since `O(N)` itself carries nonzero weights.
See more: Bezrukavnikov–Mirković, *Representations of semisimple Lie algebras in prime
characteristic and the noncommutative Springer resolution*, §6.3, unnumbered.
Catalogue: rt-def-algebra-a0e. -/
noncomputable def fiberGrading (𝒜 : ℤ → AddSubgroup A) (n : ℤ) :
    Submodule p.ResidueField (p.Fiber A) :=
  Submodule.span p.ResidueField ((fun a => (1 : p.ResidueField) ⊗ₜ[R] a) '' (𝒜 n : Set A))

end Ideal

namespace AlgebraicGeometry.Scheme.Modules

variable {X Z : Scheme.{u}}

/-- The algebra `A⁰_e = A⁰ ⊗_{O(N)} k_e`: the fibre `κ(e) ⊗ A⁰` of the `O(N)`-algebra
`A⁰ = End(E|_Ñ)ᵐᵒᵖ` (for `i : Ñ ⟶ g̃`, `O(N) = Γ(Ñ, 𝒪)`) at the point `e ∈ Spec O(N)`, given as a
prime ideal; for a closed point `e ∈ N(k)`, `κ(e) = k_e`. A ring and a `κ(e)`-algebra, graded by
`Ideal.fiberGrading`.
See more: Bezrukavnikov–Mirković, *Representations of semisimple Lie algebras in prime
characteristic and the noncommutative Springer resolution*, §6.3, unnumbered.
Catalogue: rt-def-algebra-a0e. -/
abbrev noncommutativeSpringerFiber (E : X.Modules) (i : Z ⟶ X) (e : Ideal Γ(Z, ⊤))
    [e.IsPrime] : Type u :=
  e.Fiber (E.noncommutativeSpringerResolution i)

end AlgebraicGeometry.Scheme.Modules

namespace GradedRing

variable {A σ : Type*} [Ring A] [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℤ → σ) [GradedRing 𝒜]

/-- A `ℤ`-grading is positive if all components `𝒜 n` with `n < 0` vanish and the degree-zero
component `𝒜 0` is a semisimple ring. For the slice algebra `A_e = End(⊕ᵢ E_i^S)`, graded by the
`Gm`-weights (`GradedEndAlgebra`, with `E i` the bundles `E_i^S` on `S̃'_{k,e}`), this is the
asymptotic orthogonality property.
See more: Bezrukavnikov–Mirković, *Representations of semisimple Lie algebras in prime
characteristic and the noncommutative Springer resolution*, p. 5.
Catalogue: rt-def-slice-algebra. -/
def IsPositive : Prop :=
  (∀ n < 0, ∀ a ∈ 𝒜 n, a = 0) ∧ IsSemisimpleRing (𝒜 0)

end GradedRing

namespace CategoryTheory

/-- Representatives `obj i`, `i ∈ I`, of the isomorphism classes of indecomposable direct summands
of `E` (for `E` the tilting bundle restricted to `B̂_{k,e}`, `I = I_e`): each `obj i` is
indecomposable and a summand of `E`, distinct indices give non-isomorphic objects, and every
indecomposable summand of `E` is isomorphic to some `obj i`.
See more: Bezrukavnikov–Mirković, *Representations of semisimple Lie algebras in prime
characteristic and the noncommutative Springer resolution*, §5.3.1, unnumbered.
Catalogue: rt-con-gm-equivariant-bundles-i-b-k-e-i-s-s-k-e. -/
structure IndecomposableSummands {D : Type*} [Category D] [HasZeroMorphisms D]
    [HasBinaryBiproducts D] (E : D) (I : Type*) where
  /-- The representative `E_i`. -/
  obj : I → D
  indecomposable (i : I) : Indecomposable (obj i)
  isSummand (i : I) : ∃ (s : obj i ⟶ E) (r : E ⟶ obj i), s ≫ r = 𝟙 (obj i)
  injective (i j : I) : Nonempty (obj i ≅ obj j) → i = j
  exhaustive (F : D) : Indecomposable F → (∃ (s : F ⟶ E) (r : E ⟶ F), s ≫ r = 𝟙 F) →
    ∃ i, Nonempty (F ≅ obj i)

/-- The `Gm`-equivariant bundles `Ẽ_i ∈ Coh^{Gm}(B̂_{k,e})` and `Ẽ_i^S ∈ Coh^{Gm}(S̃'_{k,e})`:
representatives `E_i` of the indecomposable summands of `E|_{B̂_{k,e}}`, `Gm`-equivariant liftings
`Ẽ_i` (objects of `CB = Coh^{Gm}(B̂_{k,e})` with `forget Ẽ_i ≅ E_i`), and `Ẽ_i^S` in
`CS = Coh^{Gm}(S̃'_{k,e})` whose restriction `resS` to the formal neighbourhood of `B_{k,e}` in
`S̃'_{k,e}` is identified with the restriction `resB Ẽ_i` (objects of `CF`).
See more: Bezrukavnikov–Mirković, *Representations of semisimple Lie algebras in prime
characteristic and the noncommutative Springer resolution*, §5.3.1, unnumbered.
Catalogue: rt-con-gm-equivariant-bundles-i-b-k-e-i-s-s-k-e. -/
structure GmEquivariantSliceBundles {CB CS CF D : Type*} [Category CB] [Category CS]
    [Category CF] [Category D] [HasZeroMorphisms D] [HasBinaryBiproducts D]
    (forget : CB ⥤ D) (resB : CB ⥤ CF) (resS : CS ⥤ CF) (E : D) (I : Type*) where
  /-- The bundles `E_i` on `B̂_{k,e}`. -/
  summands : IndecomposableSummands E I
  /-- The equivariant bundle `Ẽ_i`. -/
  lift : I → CB
  /-- `Ẽ_i` lifts `E_i`. -/
  liftIso (i : I) : forget.obj (lift i) ≅ summands.obj i
  /-- The equivariant bundle `Ẽ_i^S` on `S̃'_{k,e}`. -/
  sliceLift : I → CS
  /-- `Ẽ_i^S` restricts to `Ẽ_i` on the formal neighbourhood of `B_{k,e}`. -/
  sliceIso (i : I) : resS.obj (sliceLift i) ≅ resB.obj (lift i)

end CategoryTheory
