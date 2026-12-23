import Canon.Topology.Category.DeltaGenerated.Quillen.PiW
import Canon.Topology.Category.DeltaGenerated.Quillen.Basepoint

universe u

namespace DeltaGeneratedQuillen

open CategoryTheory HomotopicalAlgebra MorphismProperty DeltaGenerated

/-- The module's weak homotopy equivalences are the maps bijective on `π₀` and on every `πₙ` at
every basepoint (by definition). -/
theorem weakHomotopyEquivalences_iff_isPiBijective {X Y : DeltaGenerated.{u}} (f : X ⟶ Y) :
    weakHomotopyEquivalences f ↔ IsPiBijective f.hom.hom :=
  Iff.rfl

/-- H5: two-out-of-three for the weak homotopy equivalences, proved. -/
theorem h5 : H5_twoOfThree.{u} := by
  unfold H5_twoOfThree
  exact
    { comp_mem := fun f g hf hg =>
        isPiBijective_comp (f := f.hom.hom) (g := g.hom.hom) hf hg
      of_postcomp := fun f g hg hfg =>
        isPiBijective_of_postcomp (f := f.hom.hom) (g := g.hom.hom) hg hfg
      of_precomp := fun f g hf hfg =>
        isPiBijective_of_precomp (f := f.hom.hom) (g := g.hom.hom) hf hfg }

end DeltaGeneratedQuillen
