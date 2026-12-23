import Canon.Topology.Knot.Khovanov.BarNatan
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.HomotopyCategory
import Mathlib.CategoryTheory.Preadditive.Mat

noncomputable section

open CategoryTheory Limits Set

universe u

namespace HomologicalComplex

variable {ι : Type*} {V : Type u} [Category V] [Preadditive V] {c : ComplexShape ι}
  {A B : HomologicalComplex V c}

/-- `G : Ωa → Ωb` is a strong deformation retract, with inclusion `F : Ωb → Ωa` and homotopy maps
`h` on `Ωa`: `GF = I`, `I - FG = dh + hd` and `hF = 0` (in Mathlib's order: `F ≫ G = 𝟙`, a homotopy
from `𝟙` to `G ≫ F`, `F ≫ h = 0`).
See more: Bar-Natan, Khovanov's homology for tangles and cobordisms, Definition 4.3.
Catalogue: qt-def-strong-deformation-retract. -/
structure StrongDeformationRetract (G : A ⟶ B) where
  /-- The inclusion `F : Ωb → Ωa` in the strong deformation retract. -/
  inclusion : B ⟶ A
  /-- The homotopy maps `h : Ωa^r → Ωa^{r-1}` with `I - FG = dh + hd`. -/
  homotopy : Homotopy (𝟙 A) (G ≫ inclusion)
  inclusion_comp : inclusion ≫ G = 𝟙 B
  inclusion_comp_homotopy : ∀ i j, inclusion.f i ≫ homotopy.hom i j = 0

end HomologicalComplex
