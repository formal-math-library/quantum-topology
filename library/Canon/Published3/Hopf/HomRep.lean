/-
The action of a Hopf algebra on the linear maps between two representations.
-/
import Canon.Hopf.Representation

/-!
# Linear maps between representations of a Hopf algebra

## Main definitions

* `Published3.homRep ρ σ`: the representation of a Hopf algebra on the linear maps between the
  spaces of two representations `ρ` and `σ`.
-/

namespace Published3

open HopfAlgebra

variable {R A V W : Type*} [CommSemiring R] [Semiring A] [HopfAlgebra R A]
  [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]

/-- Linear maps out of a representation `ρ`, on which `a` acts by `f ↦ f ∘ ρ (S a)`. -/
noncomputable def precompRep (ρ : A →ₐ[R] Module.End R V) (W : Type*) [AddCommMonoid W]
    [Module R W] : A →ₐ[R] Module.End R (V →ₗ[R] W) :=
  AlgHom.ofLinearMap ((LinearMap.llcomp R V V W).flip ∘ₗ ρ.toLinearMap ∘ₗ antipode R)
    (by ext; simp) fun a b => by ext; simp [antipode_mul_antidistrib]

/-- The action of a Hopf algebra on the **linear maps between two representations** `ρ : A → End V`
and `σ : A → End W`: with the coproduct `Δ a = ∑ a₁ ⊗ a₂` and the antipode `S`, an element `a` sends
the linear map `f : V → W` to `∑ σ(a₁) ∘ f ∘ ρ(S a₂)`.

See more: mpsw-cohomology-finite-dimensional p.14
Original citation: Montgomery, Hopf Algebras and Their Actions on Rings.
See more: standard notion (Drupieski, On injective modules and support varieties for the small quantum group,
arXiv:0910.2965, eq. (2.2.1); Rognes, Spectral Sequences, Definition 7.7.25) -/
noncomputable def homRep (ρ : A →ₐ[R] Module.End R V) (σ : A →ₐ[R] Module.End R W) :
    A →ₐ[R] Module.End R (V →ₗ[R] W) :=
  (Algebra.TensorProduct.lift ((Algebra.lsmul R R (V →ₗ[R] W)).comp σ) (precompRep ρ W)
    fun _ _ => LinearMap.ext fun _ => LinearMap.ext fun _ => rfl).comp (Bialgebra.comulAlgHom R A)

end Published3
