/-
The locally finite part of a Hopf algebra, with its coaction and its adjoint action.
-/
import Canon.Lemmas.FurtherTheory.QuantumDModule.CoidealSubalgebra

/-!
# The locally finite part of a Hopf algebra

The elements `x` of a Hopf algebra `U` for which `ad(U) x` is finite-dimensional form a subalgebra
`U'` with `Δ(U') ⊆ U ⊗ U'`, on which `U` acts by the adjoint action.

## Main definitions

* `Hopf.locallyFinitePart`: the subalgebra `U'` with the coaction and the action of `U`.
-/

universe u v

noncomputable section

namespace Hopf

variable (k : Type u) (U : Type v) [Field k] [Ring U] [HopfAlgebra k U]

/-- The locally finite part `U'` of a Hopf algebra `U`: the subalgebra of the elements `x` for which
`ad(U) x` is finite-dimensional, `ad(y) x = y₍₁₎ x S(y₍₂₎)`. These are the `x` that lie in a
finite-dimensional subspace `W` with `ad(U) W ⊆ W`. With `U'` come the restrictions of the coproduct
and of the adjoint action of `U`: the coaction `Δ : U' → U ⊗ U'` and the action of `U` on `U'`.

See more: jordan-quantum-d-modules p.10
Convention: with U' come the maps that the page adds to its definition, Δ : U' → U ⊗ U' and ad : U ⊗ U' → U'. They are no further data: both are restrictions of the maps of U, so that U' determines them. -/
def locallyFinitePart :
    (U' : Subalgebra k U) × Bialgebra.ComoduleAlgebra k U U' × Bialgebra.ModuleAlgebra k U U' :=
  ⟨{ carrier := {x | ∃ W : Submodule k U, Module.Finite k W ∧ x ∈ W ∧
        ∀ y : U, ∀ w ∈ W, HopfAlgebra.adjointAction (k := k) y w ∈ W}
     mul_mem' := HopfAlgebra.mul_mem_adLocallyFinitePart
     add_mem' := (HopfAlgebra.adLocallyFinitePart k U).add_mem
     algebraMap_mem' := (FurtherTheory.CoidealSubalgebra.adLocallyFinite k U).algebraMap_mem },
    FurtherTheory.CoidealSubalgebra.comoduleAlgebra
      FurtherTheory.CoidealSubalgebra.isCoidealSubalgebra_adLocallyFinite,
    FurtherTheory.CoidealSubalgebra.moduleAlgebra
      FurtherTheory.CoidealSubalgebra.adjointAction_mem_adLocallyFinite⟩

end Hopf

end
