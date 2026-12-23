/-
Sheaves of algebras that are coherent on an open subset of a scheme.
-/
import Canon.Lemmas.ShortProofs.AlgebraSheafRestrict
import Canon.ShortProofs.AlgebraSheaf

/-!
# Coherence on an open subset

A sheaf of algebras on a scheme restricts to every open subscheme.

## Main definitions

* `ShortProofs.AlgebraSheaf.IsCoherentOn A ι V`: the restriction of the sheaf of algebras `A` to the
  open subscheme `V` is coherent.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace ShortProofs.AlgebraSheaf

/-- A sheaf of `O_X`-algebras `A`, by a central map `ι` from the structure sheaf, is **coherent on
the open `V`** if its restriction to the open subscheme `V` is a coherent sheaf of `O_V`-algebras.

Original citation: Hartshorne, Algebraic Geometry.
See more: standard notion (Stacks Project, Tag 01BV) -/
def IsCoherentOn {X : Scheme.{u}} (A : TopCat.Sheaf RingCat.{u} X) (ι : X.ringCatSheaf ⟶ A)
    (V : X.Opens) : Prop :=
  IsCoherent (AlgebraSheafRestrict.restrict V.ι A) (AlgebraSheafRestrict.restrictMap V.ι ι)

end ShortProofs.AlgebraSheaf

end
