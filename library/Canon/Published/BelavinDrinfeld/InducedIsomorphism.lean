/-
The isomorphisms of root subalgebras that a Belavin–Drinfeld triple induces.
-/
import Canon.Algebra.Lie.BelavinDrinfeld.Constant

/-!
# Isomorphisms induced by a Belavin–Drinfeld triple

A Belavin–Drinfeld triple `(Γ₁, Γ₂, T)` on the roots of a Lie algebra `g` extends to isomorphisms
from the subalgebra that the root spaces of `±γ`, for `γ` in `Γ₁`, generate onto the one of `Γ₂`.
They are determined up to the choice of root vectors.

## Main definitions

* `Published.BelavinDrinfeld.IsInducedIsomorphism T θ`: the isomorphism `θ` of the two subalgebras
  is induced by the triple `T`.
-/

open LieAlgebra LieAlgebra.BelavinDrinfeld Module

namespace Published.BelavinDrinfeld

variable {K g ι : Type*} [Field K] [LieRing g] [LieAlgebra K g] {B : LinearMap.BilinForm K g}
  {H : LieSubalgebra K g} [H.IsCartanSubalgebra] {α : ι → Dual K H}

/-- An isomorphism `θ` from the subalgebra of `Γ₁` onto the subalgebra of `Γ₂` is **induced by the
Belavin–Drinfeld triple** `(Γ₁, Γ₂, T)` when, for every root `γ` in `Γ₁`, it carries the root spaces
of `γ` and of `-γ` into those of `T γ` and of `-T γ`, and the element `t_γ` of the Cartan subalgebra
to `t_{T γ}`. Here `t_γ` is the element with `B (t_γ, h) = γ h` for all `h` in the Cartan subalgebra.

See more: Schiffmann, On classification of dynamical r-matrices, arXiv:q-alg/9706017, §2; Abedin and
Burban, Algebraic geometry of Lie bialgebras defined by solutions of the classical Yang–Baxter
equation, arXiv:2012.05678 (after Belavin and Drinfeld, 1982)
Convention: no root vectors are chosen. The form is nondegenerate on the Cartan subalgebra in the usual setting, so that `t_γ` exists and is unique; where there is no `t_γ` nothing is asked of it. The labels may be any family of forms on the Cartan subalgebra. -/
def IsInducedIsomorphism (T : BelavinDrinfeldTriple (H.dualForm B) α)
    (θ : rootSubalgebra α T.source ≃ₗ⁅K⁆ rootSubalgebra α T.target) : Prop :=
  ∀ γ : T.source,
    (∀ x : rootSubalgebra α T.source, (x : g) ∈ rootSpace H (α γ) →
      (θ x : g) ∈ rootSpace H (α (T.map γ))) ∧
    (∀ x : rootSubalgebra α T.source, (x : g) ∈ rootSpace H (-α γ) →
      (θ x : g) ∈ rootSpace H (-α (T.map γ))) ∧
    ∀ t t' : H, (∀ h : H, B t h = α γ h) → (∀ h : H, B t' h = α (T.map γ) h) →
      ∃ ht : (t : g) ∈ rootSubalgebra α T.source, (θ ⟨t, ht⟩ : g) = t'

end Published.BelavinDrinfeld
