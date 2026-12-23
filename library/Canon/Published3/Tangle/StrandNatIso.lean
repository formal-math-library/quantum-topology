/-
The natural isomorphism of functors on framed tangles determined by an isomorphism at a strand.
-/
import Canon.Lemmas.Links3.Tangle.StrandIso

/-!
# Natural isomorphisms on framed tangles

A braided monoidal functor on the category of framed tangles is determined, up to isomorphism, by
its value at one strand and by the value of the full turn of this strand.  The isomorphism between
two such functors is the one that is defined here.

## Main definitions

* `Published3.strandNatIso s F G u hu`: the monoidal natural isomorphism from `F` to `G` with the
  component `u` at the strand of the sign `s`.
-/

universe v u

open CategoryTheory MonoidalCategory TangleB

namespace Published3

/-- The **natural isomorphism determined by an isomorphism at a strand**.  Let `F` and `G` be
braided monoidal functors from the category of framed tangles to a braided monoidal category, and
let `u` be an isomorphism between their values at the one-letter word `[s]` that respects the twist:
it commutes with the values of the full turn of the strand.  The result is the natural isomorphism
from `F` to `G` that is monoidal and has the component `u` at `[s]`.  There is exactly one.

See more: egno-tensor-categories p.233
See more: standard notion (M. C. Shum, Tortile tensor categories: framed tangles are free on one object)
Convention: the source compares two functors to a ribbon category with the same value at the generating object; here the values may differ by an isomorphism, either one-letter word may be taken, and the target need only be braided. -/
noncomputable def strandNatIso {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] (s : Bool) (F G : FT ⥤ C) [F.Braided] [G.Braided]
    (u : F.obj (FT.of [s]) ≅ G.obj (FT.of [s]))
    (hu : F.map (FT.twist.hom.app (FT.of [s])) ≫ u.hom =
      u.hom ≫ G.map (FT.twist.hom.app (FT.of [s]))) : F ≅ G :=
  Classical.choose (show ∃ α : F ≅ G, NatTrans.IsMonoidal α.hom ∧
    α.hom.app (FT.of [s]) = u.hom from (existsUnique_natIso s F G u hu).exists)

end Published3
