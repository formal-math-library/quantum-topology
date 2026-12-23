/-
Stable homotopy classes of maps of pointed spaces.
-/
import Canon.Lemmas.Topology.SuspensionHomotopy
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.Types.ColimitType

/-!
# Stable homotopy classes of maps

For pointed spaces `X` and `Y` and a natural number `n`, the pointed maps from the `n`-fold
reduced suspension `Σ^n X` to `Σ^n Y` have classes under pointed homotopy, which form the set
`[Σ^n X, Σ^n Y]`.  The reduced suspension of maps sends `[Σ^n X, Σ^n Y]` to
`[Σ^(n + 1) X, Σ^(n + 1) Y]`.  The stable homotopy classes of maps from `X` to `Y` are the
elements of the colimit `{X, Y}` of this sequence of sets.

Suspensions are the reduced suspensions `PointedTopCat.suspension` and their iterates
`PointedTopCat.iteratedSuspension`; pointed homotopy is `PointedTopCat.homotopic`.

## Main definitions

* `Topology.stableHomotopySystem X Y`: the sequence of the sets `[Σ^n X, Σ^n Y]` and the
  suspension maps between them, as a functor from the natural numbers.
* `Topology.StableHomotopyClasses X Y`: the set `{X, Y}` of the stable homotopy classes of maps.
* `Topology.StableHomotopyClasses.of n f`: the stable homotopy class of a pointed map
  `f : Σ^n X ⟶ Σ^n Y`.
-/

universe u

open CategoryTheory

namespace Topology

open PointedTopCat (iteratedSuspension suspension homotopic)

/-- The directed system of the sets `[Σ^n X, Σ^n Y]` of the classes, under pointed homotopy, of
the pointed maps from the `n`-fold reduced suspension of `X` to that of `Y`, indexed by the
natural numbers `n`.  The map from `[Σ^n X, Σ^n Y]` to the next set sends the class of a pointed
map to the class of its reduced suspension. -/
def stableHomotopySystem (X Y : PointedTopCat.{u}) : ℕ ⥤ Type u :=
  Functor.ofSequence
    (X := fun n => Quot (homotopic (X := (iteratedSuspension n).obj X)
      (Y := (iteratedSuspension n).obj Y)))
    fun _ => ↾(Quot.map suspension.map fun _ _ h => PointedTopCat.homotopic_suspension_map h)

/-- The set `{X, Y}` of the *stable homotopy classes of maps* from a pointed space `X` to a
pointed space `Y`: the colimit `colim_n [Σ^n X, Σ^n Y]` of the sets of the classes, under
pointed homotopy, of the pointed maps between the `n`-fold reduced suspensions, along the
suspension of maps.

See more: schwede-symmetric-spectra p.290; schwede-symmetric-spectra p.290
Convention: the colimit of the sequence of sets is the type `CategoryTheory.Functor.ColimitType` of Mathlib: the quotient of the disjoint union of the sets `[Σ^n X, Σ^n Y]` which identifies a class with its images in the later sets. -/
def StableHomotopyClasses (X Y : PointedTopCat.{u}) : Type u :=
  (stableHomotopySystem X Y).ColimitType

/-- The stable homotopy class of a pointed map `f : Σ^n X ⟶ Σ^n Y`: the image in the colimit
`{X, Y}` of its class in `[Σ^n X, Σ^n Y]`. -/
def StableHomotopyClasses.of {X Y : PointedTopCat.{u}} (n : ℕ)
    (f : (iteratedSuspension n).obj X ⟶ (iteratedSuspension n).obj Y) :
    StableHomotopyClasses X Y :=
  (stableHomotopySystem X Y).ιColimitType n (Quot.mk _ f)

end Topology
