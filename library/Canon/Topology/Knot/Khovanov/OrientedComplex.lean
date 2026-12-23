import Canon.Topology.Knot.Khovanov.Basic
import Canon.Lemmas.Khovanov.SaddleDegree

/-!
# The bigraded Khovanov complex of an oriented diagram

The edge maps lower the internal degree by one, so the differential keeps the quantum degree
`q = p + i + n₊ - n₋`, and the complex of an oriented diagram splits by `q`.

## Main definitions

* `Khovanov.PlaneDiagram.KhovanovCube.qGrading`: the groups `C^{i,j}(D)`.
* `Khovanov.PlaneDiagram.KhovanovCube.orientedComplex`: for each `j`, the complex `C^{*,j}(D)`.
-/

open CategoryTheory
open scoped TensorProduct DirectSum

noncomputable section

namespace Khovanov

set_option maxSynthPendingDepth 3

namespace PlaneDiagram.KhovanovCube

variable {D : PlaneDiagram} {R : Type} [CommRing R] (K : D.KhovanovCube R)

/-- The number of negative crossings of the diagram, the shift of the homological degree. -/
abbrev offset (D : PlaneDiagram) : ℤ :=
  (Finset.univ.filter fun x => D.crossingUnit x = -1).card

/-- The piece `C^{i,j}(D)` of quantum degree `j` in the homological degree `i`: labellings of the
circles of the smoothings with `|v| - n₋ = i` whose internal degree `p` has
`p + i + n₊ - n₋ = j`, with `n₊` and `n₋` the numbers of positive and of negative crossings of
the oriented diagram.

See more: rasmussen-slice-genus p.4
See more: lawson-lipshitz-sarkar-burnside p.8
See more: rasmussen-slice-genus p.4 -/
def qGrading (i j : ℤ) : Submodule R (ChainGroup R K.cube.res (offset D) i) :=
  Khovanov.qGrading R K.cube.res D.crossingUnit i j

/-- The differential of the cube maps `C^{i,j}(D)` into `C^{i+1,j}(D)`. -/
theorem differential_mem (i j : ℤ) (v : ChainGroup R K.cube.res (offset D) i)
    (hv : v ∈ K.qGrading i j) :
    differential R K.edge K.cubeComplex.sign (offset D) i v ∈ K.qGrading (i + 1) j :=
  K.cubeComplex.map_differential_qGrading_le D.crossingUnit i j (Submodule.mem_map_of_mem hv)

/-- The Khovanov complex of the oriented diagram in quantum degree `j`: the groups `C^{i,j}(D)`,
with `i = |v| - n₋`, and the signed sum of the saddle maps. As `j` varies these are the summands
of the bigraded complex `C(D)`, the shift by `[n₋]{2n₋ - n₊}` of the complex of the cube.

See more: lipshitz-sarkar-khovanov-homotopy-type p.10
See more: lipshitz-sarkar-steenrod-square p.4
See more: lawson-lipshitz-sarkar-burnside p.8
See more: rasmussen-slice-genus p.4
Convention: one complex for each quantum degree `j`; the whole bigraded complex is their sum. -/
def orientedComplex (j : ℤ) : CochainComplex (ModuleCat.{0} R) ℤ :=
  CochainComplex.of (fun i => ModuleCat.of R (K.qGrading i j))
    (fun i => ModuleCat.ofHom ((differential R K.edge K.cubeComplex.sign (offset D) i).restrict
      (K.differential_mem i j)))
    fun i => by
      rw [← ModuleCat.ofHom_comp, ← ModuleCat.ofHom_zero]
      refine congrArg ModuleCat.ofHom (LinearMap.ext fun v => Subtype.ext ?_)
      exact LinearMap.congr_fun (K.cubeComplex.d_comp_d (offset D) i) v.1

end PlaneDiagram.KhovanovCube

end Khovanov
