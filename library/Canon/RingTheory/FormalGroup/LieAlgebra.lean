import Canon.Algebra.Lie.UniversalEnveloping
import Canon.RingTheory.Bialgebra.Basic
import Canon.RingTheory.FormalGroup.CovariantBialgebra

noncomputable section

namespace UniversalEnvelopingAlgebra

variable (R : Type*) [CommRing R] {L : Type*} [LieRing L] [LieAlgebra R L] {n : ℕ}

/-- The PBW monomial `x^k = x₁^{k₁} x₂^{k₂} ⋯ xₙ^{kₙ} ∈ Ug` of a family `x₁, …, xₙ` of elements of
the Lie algebra `g`, the factors taken in the order of the indices.
See more: Hazewinkel, Formal Groups and Applications, (37.4.1)-(37.4.3), p. 496.
Catalogue: ht-con-universal-enveloping-algebra-pbw-basis-and-hopf-algebra-stru. -/
def pbwMonomial (x : Fin n → L) (k : Fin n →₀ ℕ) : UniversalEnvelopingAlgebra R L :=
  (List.ofFn fun i ↦ ι R (x i) ^ k i).prod

/-- The order (PBW) filtration `U^m g ⊆ Ug`: the `R`-submodule spanned by the PBW monomials `x^k`
with `|k| = k₁ + ⋯ + kₙ ≤ m`.
See more: Hazewinkel, Formal Groups and Applications, p. 496, unnumbered (between (37.4.5) and
Lemma (37.4.6)); and p. 497, unnumbered (in the proof of Theorem (37.4.7)).
Catalogue: ht-con-order-pbw-filtration-of-a-universal-enveloping-algebra. -/
def pbwFiltration (x : Fin n → L) (m : ℕ) : Submodule R (UniversalEnvelopingAlgebra R L) :=
  Submodule.span R (pbwMonomial R x '' {k | k.degree ≤ m})

end UniversalEnvelopingAlgebra

namespace MvFormalGroup.CovariantBialgebra

variable {A : Type*} [CommRing A] {n : ℕ}

/-- The order filtration `U^m(F) ⊆ U(F)` of the covariant bialgebra: the `A`-submodule spanned by
the basis elements `Z_k` with `|k| = k₁ + ⋯ + kₙ ≤ m`.
See more: Hazewinkel, Formal Groups and Applications, p. 496, unnumbered (between (37.4.5) and
Lemma (37.4.6)); and p. 497, unnumbered (in the proof of Theorem (37.4.7)).
Catalogue: ht-con-order-pbw-filtration-of-a-universal-enveloping-algebra. -/
def orderFiltration (F : MvFormalGroup A n) (m : ℕ) : Submodule A F.CovariantBialgebra :=
  Submodule.span A (dualMonomial '' {k | k.degree ≤ m})

/-- The canonical map `ψ : L(F) → U(F)`, `eᵢ ↦ Z_{e(i)}` (the functional `f ↦ ∂f/∂Xᵢ(0)`), on the
module `Aⁿ` underlying the Lie algebra `L(F)`: `ψ(v) = Σᵢ vᵢ Z_{e(i)}`.
See more: Hazewinkel, Formal Groups and Applications, (37.4.4)-(37.4.5), p. 496.
Catalogue: ht-con-canonical-lie-homomorphism-from-the-lie-algebra-of-a-formal. -/
def ofLieAlgebra (F : MvFormalGroup A n) : (Fin n → A) →ₗ[A] F.CovariantBialgebra :=
  Fintype.linearCombination A fun i ↦ dualMonomial (F := F) (Finsupp.single i 1)

/-- The homomorphism `φ : UL → U(F)` induced by `ψ`, for a Lie algebra `L` over `A` with basis
`b` (identifying `L` with `Aⁿ`): an `A`-linear map which is unital, multiplicative for the product
of `U(F)`, and sends `ι(x)` to `ψ(b-coordinates of x)`, so `φ(ι bᵢ) = Z_{e(i)}`. Such a map is
unique; for `L = L(F)` it exists by the universal property, `ψ` being a Lie homomorphism.
See more: Hazewinkel, Formal Groups and Applications, (36.2.4)-(36.2.5), p. 483.
Catalogue: ht-con-induced-homomorphism-from-the-universal-enveloping-algebra-o. -/
@[ext]
structure EnvelopingHom (F : MvFormalGroup A n) (L : Type*) [LieRing L] [LieAlgebra A L]
    (b : Module.Basis (Fin n) A L) where
  /-- The underlying `A`-linear map `UL → U(F)`. -/
  toLinearMap : UniversalEnvelopingAlgebra A L →ₗ[A] F.CovariantBialgebra
  /-- `φ(1) = 1 = Z_0`. -/
  map_one' : toLinearMap 1 = 1
  /-- `φ(u v) = φ(u) φ(v)`, for the product of `U(F)` dual to `F(X, Y)`. -/
  map_mul' (u v : UniversalEnvelopingAlgebra A L) :
    toLinearMap (u * v) = toLinearMap u * toLinearMap v
  /-- `φ(ι x) = ψ(x)`, `x` read in the basis `b`. -/
  map_ι' (x : L) : toLinearMap (UniversalEnvelopingAlgebra.ι A x) = ofLieAlgebra F (b.equivFun x)

end MvFormalGroup.CovariantBialgebra
