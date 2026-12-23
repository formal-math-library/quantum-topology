import Canon.Analysis.VonNeumannAlgebra.Subfactor.Bimodule
import Canon.Analysis.VonNeumannAlgebra.Subfactor.Bimodule.Sanity

open VonNeumannAlgebra VonNeumannAlgebra.StandardForm

namespace QT.Witnesses.Analysis.VonNeumannAlgebra.Subfactor.Bimodule

/-- The factor `M₂(ℂ) = B(ℂ²)` on `ℂ²`, as an object of `MOR` and `BIM`. -/
noncomputable def matrixTwo : VonNeumannAlgCat.{0} := ⟨C2, fullOps C2⟩

/-- The unital normal embedding `ℂ → M₂(ℂ)`, `z ↦ z · 1`, a 1-morphism of `MOR`. -/
noncomputable def scalarEmbed : NormalStarAlgHom scalarOps (fullOps C2) where
  toStarAlgHom := StarAlgHom.codRestrict (scalarAct C2) (fullOps C2).toStarSubalgebra
    fun _ => StarSubalgebra.mem_top
  isNormal := isNormalMap_scalarAct C2

/-- The Morita `M₂(ℂ)`–`ℂ` bimodule `ℂ²`: `M₂(ℂ)` acts by matrices, `ℂ` by scalars. -/
noncomputable def moritaC2 : Bimodule (fullOps C2) scalarOps := moritaBimodule C2

/-- Non-degeneracy: the embedding sends `z` to `z · 1`, so it is injective. -/
theorem scalarEmbed_apply (y : scalarOps.toStarSubalgebra) :
    ((scalarEmbed y : (fullOps C2).toStarSubalgebra) : C2 →L[ℂ] C2) =
      (y : ℂ →L[ℂ] ℂ) 1 • (1 : C2 →L[ℂ] C2) :=
  rfl

/-- Non-degeneracy: the Morita bimodule `ℂ²` is two-dimensional. -/
theorem finrank_moritaC2 : Module.finrank ℂ moritaC2.space = 2 :=
  finrank_euclideanSpace_fin

end QT.Witnesses.Analysis.VonNeumannAlgebra.Subfactor.Bimodule

