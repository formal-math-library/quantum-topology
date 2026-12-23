/-
The category of cobordisms with one interval.
-/
import Canon.Topology.Knot.Khovanov.TangleOneOne.BuildingBlock
import Canon.Lemmas.BarNatan.IntervalGeneration
import Canon.Lemmas.BarNatan.CompAssoc
import Mathlib.CategoryTheory.Category.Cat

/-!
# The category `M1`

The objects are circles beside one interval, the morphisms the surfaces between them that are
composites of building blocks. By `Khovanov.isGenerated` these are all the surfaces.

## Main definitions

* `Khovanov.IntervalObject`: the objects.
* `Khovanov.IntervalCob`: the category.
-/

open CategoryTheory

namespace Khovanov

open BarNatan

/-- An object of `M1`: finitely many circles beside one interval, recorded as a smoothing with the
two boundary points `0` and `1`, whose only arc is the interval. Boundary point `1` is the first end
of the interval and `0` the second. -/
structure IntervalObject : Type 1 where
  /-- The circles and the interval. -/
  smoothing : Smoothing 2

/-- The category structure of `M1`. A morphism from `α` to `β` is the class of an oriented compact
surface bounded by `α`, `β` and two side intervals joining first end to first end and second end to
second end, up to orientation-preserving diffeomorphisms that fix `α` and `β`, provided that it
is a composite of building blocks. Composition glues along the middle object; the identities are
the products with an interval.

See more: standard textbooks
Convention: a class of surfaces is recorded, by the classification of surfaces, as a `BarNatan.Cobordism`: which boundary circles lie on one component, the genus of each, and the genera of the components without boundary; the orientations of the circles are those induced by the surface and are not recorded. -/
instance IntervalCob.category : Category.{0} IntervalObject where
  Hom α β := {C : Cobordism α.smoothing β.smoothing // IsGenerated C}
  id α := ⟨Cobordism.id α.smoothing, isGenerated _⟩
  comp f g := ⟨f.1.comp g.1, f.2.comp g.2⟩
  id_comp f := Subtype.ext (Cobordism.id_comp f.1)
  comp_id f := Subtype.ext (Cobordism.comp_id f.1)
  assoc f g h := Subtype.ext (Cobordism.comp_assoc f.1 g.1 h.1)

/-- **The category `M1`** of `(1 + 1)`-cobordisms with one interval. Its objects are finitely many
circles beside one interval with a first and a second end; its morphisms are the classes of oriented
compact surfaces, composites of building blocks, that are bounded by the two objects and by two side
intervals joining equal ends; composition glues, and the identities are products with an interval.

See more: standard textbooks
Convention: boundary point `1` is the first end of the interval and `0` the second, so that a surface induces the orientation from first to second end on the target interval and the reverse on the source interval; surfaces are recorded as in `IntervalCob.category`. -/
abbrev IntervalCob : Cat.{0, 1} := ⟨IntervalObject, IntervalCob.category⟩

namespace IntervalCob

variable {α β γ : IntervalCob}

/-- The surface of a morphism. -/
def surface (f : α ⟶ β) : Cobordism α.smoothing β.smoothing := f.1

/-- A surface as a morphism: every surface is a composite of building blocks. -/
def homMk (C : Cobordism α.smoothing β.smoothing) : α ⟶ β := ⟨C, isGenerated C⟩

/-- Morphisms with the same surface are equal. -/
@[ext] theorem hom_ext {f g : α ⟶ β} (h : surface f = surface g) : f = g := Subtype.ext h

theorem surface_homMk (C : Cobordism α.smoothing β.smoothing) : surface (homMk C) = C := rfl

theorem surface_comp (f : α ⟶ β) (g : β ⟶ γ) : surface (f ≫ g) = (surface f).comp (surface g) :=
  rfl

theorem surface_id (α : IntervalCob) : surface (𝟙 α) = Cobordism.id α.smoothing := rfl

/-- A renaming of the circles as an isomorphism of `M1`. -/
def isoOfRename {α β : IntervalCob} (a : α.smoothing.Iso β.smoothing) : α ≅ β where
  hom := homMk (Cobordism.ofIso a)
  inv := homMk (Cobordism.ofIso a.symm)
  hom_inv_id := hom_ext (Cobordism.ofIso_comp_ofIso_symm a)
  inv_hom_id := hom_ext (Cobordism.ofIso_symm_comp_ofIso a)

end IntervalCob

end Khovanov
