import Canon.Published2.DayConvolution.Monoidal

/-!
# The braided monoidal category of linear presheaves

For a linear braided monoidal category `C` the monoidal category of linear presheaves on `C`, with Day
convolution as tensor product, is braided.

## Main definitions

* `Published2.DayConvolution.braidedCategory d`: the braiding of the monoidal category of linear
  presheaves.
-/

universe v u

noncomputable section

namespace Published2.DayConvolution

open CategoryTheory MonoidalCategory
open CategoryTheory.Linear (LeftModule DayConvolution)

variable {k : Type v} [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The **braiding of the Day convolution monoidal structure** on the category of linear presheaves on
a linear braided monoidal category `C`, induced by the braiding of `C`.

See more: gjs-finiteness-skein-modules p.9
Convention: as for the monoidal structure, a Day convolution is chosen for any two presheaves. -/
@[instance_reducible]
def braidedCategory [BraidedCategory C] (d : ∀ F G : LeftModule k C, DayConvolution k F G) :
    @BraidedCategory (LeftModule k C) _ (monoidalCategory d) :=
  letI := monoidalCategory d
  { braiding := fun F G => braiding (d F G) (d G F)
    braiding_naturality_right := fun _ _ _ _ => braiding_naturality _ _ _ _ _ _
    braiding_naturality_left := fun _ _ => braiding_naturality _ _ _ _ _ _
    hexagon_forward := fun _ _ _ => hexagon_forward _ _ _ _ _ _ _ _ _ _ _
    hexagon_reverse := fun _ _ _ => hexagon_reverse _ _ _ _ _ _ _ _ _ _ _ }

end Published2.DayConvolution
