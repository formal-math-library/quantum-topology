/-
The universal quantum trace of a Hopf algebra.
-/
import Canon.Hopf.Adjoint

/-!
# The universal quantum trace

Let `A` be a Hopf algebra over a commutative ring `R`. It acts on itself by the left adjoint
action `x ▷ y = ∑ x₁ * y * S x₂`, which is `Hopf.adjoint`.

* `Published3.adjointRelations R A`: the submodule `N` of `A` spanned by the elements
  `x ▷ y - ε x • y`, so that `A ⧸ N` is the module of coinvariants of the adjoint action.
* `Published3.universalQuantumTrace R A`: the projection `A → A ⧸ N`.
-/

namespace Published3

variable (R A : Type*) [CommRing R] [Ring A] [HopfAlgebra R A]

/-- The submodule `N` of a Hopf algebra `A` by which one divides to get the coinvariants `A ⧸ N`
of the left adjoint action `▷`: the `R`-linear span of the elements `x ▷ y - ε x • y`, where `x`
and `y` run through `A` and `ε` is the counit.

See more: habiro-bottom-tangles p.42 -/
noncomputable def adjointRelations : Submodule R A :=
  Submodule.span R
    (Set.range fun p : A × A => Hopf.adjoint R p.1 p.2 - Coalgebra.counit (R := R) p.1 • p.2)

/-- The *universal quantum trace* of a Hopf algebra `A`: the projection of `A` onto the module of
coinvariants of its left adjoint action.

See more: habiro-bottom-tangles p.43 -/
noncomputable def universalQuantumTrace : A →ₗ[R] A ⧸ adjointRelations R A :=
  (adjointRelations R A).mkQ

end Published3
