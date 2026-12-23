/-
The positive roots of a Coxeter group.
-/
import Canon.Published3.Coxeter.Root

/-!
# The positive roots of a Coxeter group

The simple roots of a Coxeter group form a basis of the space on which it acts.  A root is positive
when it has no negative coordinate in this basis.  Every root is positive or the negative of a
positive root, and a simple reflection permutes the positive roots other than its own simple root.

## Main definition

* `Published3.Coxeter.positiveRoots M`: the set of the positive roots.
-/

namespace Published3.Coxeter

/-- The set `Φ₊` of the **positive roots** of the Coxeter group of `M`: the roots all of whose
coordinates in the basis of the simple roots are nonnegative.

See more: paris-braid-groups-artin p.16 -/
def positiveRoots {B : Type*} [Finite B] (M : CoxeterMatrix B) : Set (B → ℝ) :=
  rootSystem M ∩ Set.Ici 0

end Published3.Coxeter
