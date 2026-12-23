/-
The braiding morphisms of an invariant series.
-/
import Canon.DrinfeldCategory.Braiding

/-!
# The braiding morphisms of an invariant series

A universal R-matrix of `U(g)[[ℏ]]` is a series `R` in `ℏ` with invariant coefficients in
`U(g) ⊗ U(g)`.  On the tensor product of two topologically free `g`-modules it gives the braiding:
`R` acts, and the two factors are exchanged.

## Main definition

* `Published3.TopologicallyFreeLieModule.seriesBraiding R`: this morphism `V ⊗ W → W ⊗ V`.
-/

namespace Published3.TopologicallyFreeLieModule

universe u

open CategoryTheory _root_.TopologicallyFreeLieModule
open scoped TensorProduct

attribute [local instance] LieRing.ofAssociativeRing

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g]

/-- The **braiding morphism** `V ⊗ W → W ⊗ V` of a series `R` with invariant coefficients in
`U(g) ⊗ U(g)`, between topologically free modules of the Lie algebra `g`: it sends `v ⊗ w` to
`R · (v ⊗ w)`, where the first factor of `R` acts on `v` and the second one on `w`, with the two
factors exchanged.  For an invertible series it is an isomorphism.

See more: egno-tensor-categories p.215
See more: egno-tensor-categories p.285
Convention: `R` is the R-matrix of (8.8) for `U(g)[[ℏ]]`, whose coproduct is cocommutative, so that the last relation says that the coefficients of `R` are invariant; the braiding does not use the other relations, nor that `R` is invertible. -/
noncomputable def seriesBraiding
    (R : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))
    (hR : ∀ n, PowerSeries.coeff n R ∈ UniversalEnvelopingAlgebra.invariants k g 2)
    (X Y : TopologicallyFreeLieModule k g) : tensorObj X Y ⟶ tensorObj Y X :=
  ⟨FormalHom.comp (FormalHom.const (TensorProduct.comm k X.V Y.V).toLinearMap)
      (FormalHom.ofSeries (actSeries₂ X Y R)), fun x => by
    refine FormalHom.comp_ofSeries_intertwines ?_ (actSeries₂_commute X Y hR x).eq
    rw [tensorObj_ρ_apply, tensorObj_ρ_apply]
    exact FormalHom.comm_intertwines (X.ρ x) (Y.ρ x)⟩

end Published3.TopologicallyFreeLieModule
