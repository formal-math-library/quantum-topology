/-
The amalgamation map of quantum tori for the twice punctured disc (Schrader and Shapiro).
-/
import Canon.QuantumGroup.ClusterRealisation.HalfTwist

/-!
# The embedding of `Z_n` in `D_n ⊗ D_n`

Amalgamation of two `D_n`-quivers into the `Z_n`-quiver gives a homomorphism of their quantum
tori in the opposite direction.

## Main definitions

* `QuantumGroup.ClusterRealisation.exponentPullback`: composition with the identification map.
* `QuantumGroup.ClusterRealisation.inclusion`: the embedding of quantum tori.
-/

namespace QuantumGroup.ClusterRealisation

open Cluster Skein

/-- Composition with the identification map, on exponents. -/
def exponentPullback (n : ℕ) :
    (TwiceVertex n → ℤ) →+ (DiscVertex n ⊕ DiscVertex n → ℤ) where
  toFun a := a ∘ amalgMap n
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The embedding of `Z_n` in `D_n ⊗ D_n` by amalgamation: the variable of a glued pair goes to
the product of the two frozen variables, every other variable to itself in its factor.

See more: schrader-shapiro-cluster-realization-u p.7; schrader-shapiro-cluster-realization-u p.18 -/
noncomputable def inclusion {k : Type*} [CommRing k] (v : kˣ) (n : ℕ) :
    TwiceTorus k v n →ₐ[k] DoubleTorus k v n :=
  QuantumTorus.map (exponentPullback n) fun a b => form_amalgamate (amalgMap n) (doubleMatrix n) a b

end QuantumGroup.ClusterRealisation
