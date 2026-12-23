import Canon.RingTheory.Coalgebra.Comodule
import Canon.RingTheory.Coalgebra.Coradical
import Mathlib.Combinatorics.Quiver.Basic
import Mathlib.RepresentationTheory.Basic
import Mathlib.RingTheory.Bialgebra.Hom
import Mathlib.RingTheory.Coalgebra.Convolution
import Mathlib.RingTheory.HopfAlgebra.Basic

noncomputable section

open Coalgebra TensorProduct WithConv

namespace HopfAlgebra

variable (R A : Type*) [CommSemiring R] [Semiring A] [HopfAlgebra R A]

/-- The paper's convention that a Hopf algebra has bijective antipode `S : A → A`.
Here it is a predicate on a Hopf algebra `A` over any commutative semiring `R` (wider than the
paper's ground field), to be added as a hypothesis where wanted; it is not a convention in force
in this library.
See more: andruskiewitsch-schneider-pointed-hopf, §Conventions, unnumbered (p. 4).
Catalogue: rt-not-convention-hopf-algebra-means-hopf-algebra-bijective-antipod. -/
def HasBijectiveAntipode : Prop :=
  Function.Bijective (antipode R : A →ₗ[R] A)

variable {R A} in
/-- The adjoint representation `ad : A → End(A)`, `ad_x(y) = x₍₁₎ y S(x₍₂₎)`
(as `x₍₁₎ (y S(x₍₂₎))`). It is stated here for a Hopf algebra over any commutative semiring `R`
(wider than the ground field fixed in the paper's Conventions on p. 4).
See more: andruskiewitsch-schneider-pointed-hopf, §1.5, unnumbered (p. 11).
Catalogue: rt-def-adjoint-representation-hopf-algebra. -/
def adjointRepresentation : A →ₗ[R] Module.End R A :=
  TensorProduct.lift ((LinearMap.mul R (Module.End R A)).compl₁₂ (LinearMap.mul R A)
    ((LinearMap.mul R A).flip ∘ₗ antipode R)) ∘ₗ comul

/-- A Hopf algebra `A` over a field `k` is **pointed** if its coradical, the sum of its simple
subcoalgebras, is the linear span of its group-like elements, the group algebra of the group
`G(A)`.  Equivalently every simple subcoalgebra is one-dimensional.

See more: andruskiewitsch-schneider-pointed-hopf p.2
See more: mpsw-cohomology-finite-dimensional p.2
Convention: any field and any dimension. -/
def IsPointed (k A : Type*) [Field k] [Ring A] [HopfAlgebra k A] : Prop :=
  Coalgebra.IsPointed k A

end HopfAlgebra

namespace BialgHom

variable {R A H : Type*} [CommSemiring R] [Semiring A] [Semiring H] [Bialgebra R A] [Bialgebra R H]

/-- The algebra of coinvariants `A^{co π} = {a ∈ A : (id ⊗ π)Δ(a) = a ⊗ 1}` of a bialgebra map
`π : A → H`, the equalizer of the algebra maps `(id ⊗ π) ∘ Δ` and `a ↦ a ⊗ 1`.
See more: andruskiewitsch-schneider-pointed-hopf, §1.5, unnumbered (p. 11).
Catalogue: rt-def-coinvariants-hopf-algebra-map. -/
def coinvariants (π : A →ₐc[R] H) : Subalgebra R A :=
  AlgHom.equalizer
    ((Algebra.TensorProduct.map (AlgHom.id R A) (π : A →ₐ[R] H)).comp (Bialgebra.comulAlgHom R A))
    Algebra.TensorProduct.includeLeft

/-- Membership in `A^{co π}` unfolds to `(id ⊗ π)Δ(a) = a ⊗ 1`.
See more: andruskiewitsch-schneider-pointed-hopf, §1.5, unnumbered (p. 11).
Catalogue: rt-def-coinvariants-hopf-algebra-map. -/
@[simp]
theorem mem_coinvariants (π : A →ₐc[R] H) (a : A) :
    a ∈ π.coinvariants ↔
      Algebra.TensorProduct.map (AlgHom.id R A) (π : A →ₐ[R] H) (comul a) = a ⊗ₜ[R] (1 : H) :=
  Iff.rfl

end BialgHom

namespace Representation

variable {k G V : Type*} [CommSemiring k] [Monoid G] [AddCommMonoid V] [Module k V]

/-- The isotypic component `M^χ = {m ∈ M : g · m = χ(g) m for all g ∈ Γ}` of type `χ : Γ → kˣ` of a
representation `ρ` of `Γ` on `M` (a `kΓ`-module).
See more: andruskiewitsch-schneider-pointed-hopf, p. 37, prose.
Catalogue: rt-not-isotypic-component. -/
def isotypicComponentOfChar (ρ : Representation k G V) (χ : G →* kˣ) : Submodule k V where
  carrier := Set.ofPred fun v => ∀ g : G, ρ g v = (χ g : k) • v
  zero_mem' g := by simp only [map_zero, smul_zero]
  add_mem' hv hw g := by simp only [map_add, hv g, hw g, smul_add]
  smul_mem' c v hv g := by simp only [map_smul, hv g, smul_comm c]

/-- Membership in `M^χ` unfolds to `g · m = χ(g) m` for all `g`.
See more: andruskiewitsch-schneider-pointed-hopf, p. 37, prose.
Catalogue: rt-not-isotypic-component. -/
@[simp]
theorem mem_isotypicComponentOfChar (ρ : Representation k G V) (χ : G →* kˣ) (v : V) :
    v ∈ ρ.isotypicComponentOfChar χ ↔ ∀ g : G, ρ g v = (χ g : k) • v :=
  Iff.rfl

end Representation

namespace Coalgebra

variable (k C : Type*) [Field k] [AddCommGroup C] [Module k C] [Coalgebra k C]

/-- The vertices of the quiver of a (pointed) coalgebra `C`: the group-like elements `G(C)`.
See more: andruskiewitsch-schneider-pointed-hopf, p. 32, prose.
Catalogue: rt-con-quiver-pointed-hopf-algebra. -/
def SkewPrimitiveQuiver : Type _ := GroupLike k C

/-- The quiver of `C`: one arrow `h ⟶ g` exactly when the `(g, h)`-skew-primitives are nontrivial,
`k(g - h) ⊊ P_{g,h}(C)`.
See more: andruskiewitsch-schneider-pointed-hopf, p. 32, prose.
Catalogue: rt-con-quiver-pointed-hopf-algebra. -/
instance SkewPrimitiveQuiver.instQuiver : Quiver (SkewPrimitiveQuiver k C) where
  Hom h g := PLift (Submodule.span k {GroupLike.val (R := k) (A := C) g - GroupLike.val h} <
    Coalgebra.skewPrimitive k (g : GroupLike k C) (h : GroupLike k C))

end Coalgebra

namespace Bialgebra

variable {R A : Type*} [CommSemiring R] [Semiring A] [Bialgebra R A]

open Algebra.TensorProduct in
/-- A Drinfeld twist (cocycle) `F ∈ (A ⊗ A)ˣ`: `(1 ⊗ F)(id ⊗ Δ)(F) = (F ⊗ 1)(Δ ⊗ id)(F)` and
`(id ⊗ ε)(F) = (ε ⊗ id)(F) = 1`.
See more: andruskiewitsch-schneider-pointed-hopf, §2.4, unnumbered, eq. (2.9)-(2.10) (p. 22).
Catalogue: rt-def-drinfeld-twist-hopf-algebra. -/
structure IsDrinfeldTwist (F : (A ⊗[R] A)ˣ) : Prop where
  /-- The cocycle condition (2.9), with `(A ⊗ A) ⊗ A` reassociated to `A ⊗ (A ⊗ A)`. -/
  cocycle : (1 : A) ⊗ₜ[R] (F : A ⊗[R] A) * map (.id R A) (comulAlgHom R A) F =
    Algebra.TensorProduct.assoc R R R A A A
      ((F : A ⊗[R] A) ⊗ₜ[R] (1 : A) * map (comulAlgHom R A) (.id R A) F)
  /-- The normalisation `(ε ⊗ id)(F) = 1` of (2.10). -/
  counit_left : Algebra.TensorProduct.lid R A (map (counitAlgHom R A) (.id R A) F) = 1
  /-- The normalisation `(id ⊗ ε)(F) = 1` of (2.10). -/
  counit_right : Algebra.TensorProduct.rid R R A (map (.id R A) (counitAlgHom R A) F) = 1

/-- The twisted comultiplication `Δ_F(x) = F Δ(x) F⁻¹` of `A^F` (the same algebra as `A`).
See more: andruskiewitsch-schneider-pointed-hopf, §2.4, unnumbered, eq. (2.9)-(2.10) (p. 22).
Catalogue: rt-def-drinfeld-twist-hopf-algebra. -/
def drinfeldTwistComul (F : (A ⊗[R] A)ˣ) : A →ₐ[R] A ⊗[R] A where
  toFun x := ↑F * comulAlgHom R A x * ↑F⁻¹
  map_one' := by simp only [map_one, mul_one, Units.mul_inv]
  map_mul' x y := by simp only [map_mul, mul_assoc, Units.inv_mul_cancel_left]
  map_zero' := by simp only [map_zero, mul_zero, zero_mul]
  map_add' x y := by simp only [map_add, mul_add, add_mul]
  commutes' r := by
    rw [AlgHom.commutes, ← Algebra.commutes, mul_assoc, Units.mul_inv, mul_one]

/-- An invertible 2-cocycle `σ : A ⊗ A → R` (a unit of the convolution algebra):
`σ(x₁, y₁) σ(x₂y₂, z) = σ(y₁, z₁) σ(x, y₂z₂)` and `σ(x, 1) = σ(1, x) = ε(x)`.
See more: andruskiewitsch-schneider-pointed-hopf, §2.4, unnumbered, p. 22, prose.
Catalogue: rt-def-doi-twist. -/
structure IsTwoCocycle (σ : (WithConv (A ⊗[R] A →ₗ[R] R))ˣ) : Prop where
  /-- The cocycle identity, as `(σ ⊗ ε) * σ(m ⊗ id) = (ε ⊗ σ) * σ(id ⊗ m)` in `Hom(A^{⊗3}, R)`. -/
  cocycle : toConv (LinearMap.mul' R R ∘ₗ TensorProduct.map σ.val.ofConv counit) *
      toConv (σ.val.ofConv ∘ₗ TensorProduct.map (LinearMap.mul' R A) LinearMap.id) =
    toConv (LinearMap.mul' R R ∘ₗ TensorProduct.map counit σ.val.ofConv ∘ₗ
        (TensorProduct.assoc R A A A).toLinearMap) *
      toConv (σ.val.ofConv ∘ₗ TensorProduct.map LinearMap.id (LinearMap.mul' R A) ∘ₗ
        (TensorProduct.assoc R A A A).toLinearMap)
  /-- `σ(x, 1) = ε(x)`. -/
  apply_tmul_one (x : A) : σ.val.ofConv (x ⊗ₜ 1) = counit x
  /-- `σ(1, x) = ε(x)`. -/
  apply_one_tmul (x : A) : σ.val.ofConv (1 ⊗ₜ x) = counit x

/-- The twisted multiplication `x ·_σ y = σ(x₁, y₁) x₂y₂ σ⁻¹(x₃, y₃)` of `A^σ`, the convolution
product `σ * m * σ⁻¹` in `Hom(A ⊗ A, A)`.
See more: andruskiewitsch-schneider-pointed-hopf, §2.4, unnumbered, p. 22, prose.
Catalogue: rt-def-doi-twist. -/
def doiTwistMul (σ : (WithConv (A ⊗[R] A →ₗ[R] R))ˣ) : A ⊗[R] A →ₗ[R] A :=
  (toConv (Algebra.linearMap R A ∘ₗ σ.val.ofConv) * toConv (LinearMap.mul' R A) *
    toConv (Algebra.linearMap R A ∘ₗ σ⁻¹.val.ofConv)).ofConv

end Bialgebra
