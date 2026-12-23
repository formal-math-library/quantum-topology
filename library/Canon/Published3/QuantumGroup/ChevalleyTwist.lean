/-
Twisting a module over a quantum group by the Chevalley involution.
-/
import Canon.Published3.QuantumGroup.ChevalleyInvolution
import Canon.Lemmas.QuantumGroup.SmallModules

/-!
# The twist of a module by the Chevalley involution

## Main definition

* `Published3.QuantumGroup.ChevalleyTwist q R V`: the module `^ωV` over `U_q(𝔤)`.
-/

noncomputable section

namespace Published3.QuantumGroup

open _root_.QuantumGroup

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} {k : Type*} [Field k]
variable (q : kˣ) (R : LatticeDatum C Λ)

/-- The twist `^ωV` of a module `V` over `U = U_q(𝔤)` by the Chevalley involution `ω`: the vector
space `V`, on which `u` in `U` acts as `ω u` acts on the module `V`.  So `E_i`, `F_i` and `K_μ` act
as `F_i`, `E_i` and `K_(-μ)` did.

See more: standard textbooks -/
def ChevalleyTwist (V : Type*) [AddCommGroup V] [Module k V] [Module (Uq k q R) V]
    [IsScalarTower k (Uq k q R) V] : Type _ :=
  RepModule ((Algebra.lsmul k k V).comp (chevalleyInvolution k q R : Uq k q R →ₐ[k] Uq k q R))
deriving AddCommGroup, Module k, Module (Uq k q R), IsScalarTower k (Uq k q R)

namespace ChevalleyTwist

variable (V : Type*) [AddCommGroup V] [Module k V] [Module (Uq k q R) V]
  [IsScalarTower k (Uq k q R) V]

/-- The identity map from `V` to its twist. -/
def of : V ≃ₗ[k] ChevalleyTwist q R V :=
  RepModule.of _

end ChevalleyTwist

end Published3.QuantumGroup

end
