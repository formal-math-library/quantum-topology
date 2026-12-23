import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.Data.Finset.Insert

/-!
# Skew cubes

A cube of objects and maps of a preadditive category, indexed by the finite subsets of a set, in
which every square anticommutes.  Such a cube is what a sum of structure maps needs in order to
square to zero: the complex of a skew cube is built in `Canon.Topology.Knot.Khovanov.Cube`.

## Main definitions

* `CategoryTheory.SkewCube I B`: a skew `I`-cube over the preadditive category `B`.
-/

universe u v w

namespace CategoryTheory

/-- A skew `I`-cube `V` over `B`: an object `V(L)` of `B` for each subset `L` of `I`, and a map
`ξ_a(L) : V(L) ⟶ V(La)` for each subset `L` and each element `a` of `I` that is not in `L`, where
`La` stands for `L` together with `a`, such that for two different elements `a`, `b` outside `L`
going from `V(L)` to `V(Lab)` by way of `V(La)` and by way of `V(Lb)` gives two maps with sum
zero.

See more: khovanov-functor-valued-tangles p.31
See more: khovanov-functor-valued-tangles p.32
See more: khovanov-functor-valued-tangles p.31
Convention: `B` need only be preadditive (an additive category is), which gives the sum of two maps; a subset is a finite subset of the type `I`, so `I` itself may be infinite; `La` is `insert a L`, and the map by way of `V(Lb)` is followed by the identification of `V` at the equal sets `insert a (insert b L)` and `insert b (insert a L)`. -/
structure SkewCube (I : Type u) [DecidableEq I] (B : Type v) [Category.{w} B] [Preadditive B] where
  /-- The object at a subset. -/
  obj : Finset I → B
  /-- The structure map from the object at `L` to the object at `L` with `a` added. -/
  map : ∀ (L : Finset I) (a : I), a ∉ L → (obj L ⟶ obj (insert a L))
  /-- The two ways around a square add up to zero. -/
  anticomm : ∀ (L : Finset I) (a b : I) (ha : a ∉ L) (hb : b ∉ L) (hab : b ∉ insert a L)
    (hba : a ∉ insert b L), map L a ha ≫ map _ b hab +
      map L b hb ≫ map _ a hba ≫ eqToHom (congrArg obj (Finset.insert_comm a b L)) = 0

end CategoryTheory
