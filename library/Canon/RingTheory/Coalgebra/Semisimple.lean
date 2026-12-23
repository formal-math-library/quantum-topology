import Canon.RingTheory.Frobenius.Comultiplication
import Canon.RingTheory.HopfAlgebra.Pointed.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Order.SupIndep
import Mathlib.RingTheory.TensorProduct.Pi

open Coalgebra TensorProduct WithConv

universe u v

namespace Pi

variable (k : Type u) (G : Type v) [CommRing k] [Group G] [Fintype G] [DecidableEq G]

/-- The comultiplication `Δ : Fun(G) → Fun(G) ⊗ Fun(G)` of the algebra of functions on a finite
group `G`: the pullback `f ↦ ((g, h) ↦ f (g h))` along the multiplication `G × G → G`, read
through the identification `Fun(G × G) = Fun(G) ⊗ Fun(G)` (`x ⊗ y ↦ ((g, h) ↦ x g · y h)`).
See more: drinfeld-icm-1986, p. 798 (900), §1, prose.
Catalogue: qt-def-comultiplication. -/
noncomputable def comulOfGroup : (G → k) →ₐ[k] (G → k) ⊗[k] (G → k) :=
  (Algebra.TensorProduct.piScalarRight k k (G → k) G).symm.toAlgHom.comp
    (AlgHom.pi fun h => AlgHom.pi fun g => Pi.evalAlgHom k (fun _ : G => k) (g * h))

end Pi

namespace Coalgebra

variable (k : Type u) (C : Type v) [Field k] [AddCommGroup C] [Module k C] [Coalgebra k C]

/-- A coalgebra `C` is simple if `C` itself is a simple subcoalgebra, i.e. it has no
subcoalgebras other than `0` and `C` (equivalently, finite-dimensional with `C*` a simple algebra).
See more: egno-tensor-categories, §1.13, unnumbered.
Catalogue: qt-def-simple-coalgebra. -/
def IsSimple : Prop :=
  (⊤ : Submodule k C).IsSimpleSubcoalgebra

/-- A coalgebra `C` is cosemisimple if it is a direct sum of simple subcoalgebras: some set of
simple subcoalgebras is independent and spans `C`.
See more: egno-tensor-categories, Definition 1.13.4.
Catalogue: qt-def-cosemisimple-coalgebra. -/
def IsCosemisimple : Prop :=
  ∃ S : Set (Submodule k C), (∀ D ∈ S, D.IsSimpleSubcoalgebra) ∧ sSupIndep S ∧ sSup S = ⊤

end Coalgebra

namespace HopfAlgebra

variable (k : Type u) (H : Type v) [Field k] [Ring H] [HopfAlgebra k H]

/-- A Hopf algebra `H` is coconnected if every simple right comodule has trivial coaction: for
every nonzero right comodule `M` whose only subcomodules (`N` with `π(N) ⊆ N ⊗ H`) are `0` and
`M`, the coaction is `π(m) = m ⊗ 1`.
See more: egno-tensor-categories, §5.16.1, p. 117 prose.
Catalogue: qt-def-coconnected-hopf-algebra. -/
def IsCoconnected : Prop :=
  ∀ (M : Type v) [AddCommGroup M] [Module k M] (P : RightComodule k H M), Nontrivial M →
    (∀ N : Submodule k M,
      (∀ m ∈ N, P.coact m ∈ Submodule.map₂ (TensorProduct.mk k M H) N ⊤) → N = ⊥ ∨ N = ⊤) →
    ∀ m : M, P.coact m = m ⊗ₜ 1

variable {k H}

/-- The Frobenius algebra `Q_L = (H, m, η, Δ̃_L, ε̃_L)` of a finite-dimensional Hopf algebra `H`
attached to a nonzero left integral `φ_L` of the dual Hopf algebra `Ĥ` (`ψ φ_L = ψ(1) φ_L` for
every `ψ ∈ Ĥ`): the coalgebra structure `ε̃_L = φ_L`, `Δ̃_L = LinearMap.frobeniusComul φ_L` on the
algebra `H`.
See more: muger-subfactors-categories-i, p. 40, prose, preceding Proposition 6.7.
Catalogue: qt-con-the-frobenius-algebras-q-l-q-r-attached-to-a-hopf-algebra-vi. -/
@[instance_reducible]
noncomputable def frobeniusLeft [FiniteDimensional k H] (φ : {φ : Module.Dual k H // φ ≠ 0 ∧
    ∀ ψ : WithConv (H →ₗ[k] k), ψ * toConv φ = ψ.ofConv 1 • toConv φ}) : CoalgebraStruct k H where
  comul := LinearMap.frobeniusComul φ.1
  counit := φ.1

/-- The Frobenius algebra `Q_R = (H, m, η, Δ̃_R, ε̃_R)` of a finite-dimensional Hopf algebra `H`
attached to a nonzero right integral `φ_R` of the dual Hopf algebra `Ĥ` (`φ_R ψ = ψ(1) φ_R` for
every `ψ ∈ Ĥ`): the coalgebra structure `ε̃_R = φ_R`, `Δ̃_R = LinearMap.frobeniusComul φ_R` on the
algebra `H`.
See more: muger-subfactors-categories-i, p. 40, prose, preceding Proposition 6.7.
Catalogue: qt-con-the-frobenius-algebras-q-l-q-r-attached-to-a-hopf-algebra-vi. -/
@[instance_reducible]
noncomputable def frobeniusRight [FiniteDimensional k H] (φ : {φ : Module.Dual k H // φ ≠ 0 ∧
    ∀ ψ : WithConv (H →ₗ[k] k), toConv φ * ψ = ψ.ofConv 1 • toConv φ}) : CoalgebraStruct k H where
  comul := LinearMap.frobeniusComul φ.1
  counit := φ.1

end HopfAlgebra
