/-
The groupoid of ℤ/2-graded lines.
-/
import Mathlib.CategoryTheory.Groupoid
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.PicardGroup

/-!
# The groupoid of graded lines

A line over a commutative ring is an invertible module; over a field it is a vector space of
dimension one.  A `ℤ/2`-graded line is a line with a degree, even or odd.

* `Published2.SuperLine R`: the graded lines over the ring `R`.
* `Published2.SuperLine.groupoid`: the groupoid of graded lines and their isomorphisms.
-/

namespace Published2

open CategoryTheory

universe u

/-- A **`ℤ/2`-graded line** (super line) over the commutative ring `R`: an invertible `R`-module
with a degree in `ℤ/2`. The line is even when the degree is `0` and odd when it is `1`.

See more: freed-hopkins-reflection-positivity-invertible-phases p.52
See more: freed-hopkins-reflection-positivity-invertible-phases p.53
Convention: the ring is arbitrary; the source has the complex numbers, where the invertible modules are the vector spaces of dimension one. -/
structure SuperLine (R : Type u) [CommRing R] where
  /-- The line. -/
  line : ModuleCat.{u} R
  /-- It is an invertible module. -/
  invertible : Module.Invertible R line
  /-- The degree. -/
  degree : ZMod 2

namespace SuperLine

variable {R : Type u} [CommRing R]

/-- An **isomorphism of graded lines**: an isomorphism of the modules, for lines of the same
degree.

See more: freed-hopkins-reflection-positivity-invertible-phases p.52 -/
@[ext]
structure Hom (L M : SuperLine R) where
  /-- The degrees agree. -/
  degree_eq : L.degree = M.degree
  /-- The isomorphism of the lines. -/
  iso : L.line ≅ M.line

/-- The **groupoid of graded lines**: the morphisms are the isomorphisms that respect the degree.

See more: freed-hopkins-reflection-positivity-invertible-phases p.52 -/
instance groupoid : Groupoid (SuperLine R) where
  Hom := Hom
  id L := ⟨rfl, Iso.refl L.line⟩
  comp f g := ⟨f.1.trans g.1, f.2 ≪≫ g.2⟩
  id_comp f := Hom.ext (Iso.refl_trans f.2)
  comp_id f := Hom.ext (Iso.trans_refl f.2)
  assoc f g h := Hom.ext (Iso.trans_assoc f.2 g.2 h.2)
  inv f := ⟨f.1.symm, f.2.symm⟩
  inv_comp f := Hom.ext (Iso.symm_self_id f.2)
  comp_inv f := Hom.ext (Iso.self_symm_id f.2)

end SuperLine

end Published2
