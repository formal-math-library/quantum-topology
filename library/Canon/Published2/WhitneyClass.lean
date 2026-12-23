/-
Maps of classes of Whitney disks, and Whitney disks with a constant point added.
-/
import Canon.HeegaardFloer.Holomorphic.WhitneyDisk
import Canon.Lemmas.SymmetricProduct.Basic

/-!
# Maps of classes of Whitney disks

A continuous map of spaces with two subsets each sends Whitney disks to Whitney disks, and so
classes of Whitney disks to classes.  When a Heegaard diagram is stabilised, two new curves meet in
one point `c`.  Adding this point to all the tuples of a symmetric product sends a class `φ` of
Whitney disks from `x` to `y` to the class `φ × {c}` from `x × {c}` to `y × {c}`.

## Main definitions

* `Published2.WhitneyClass.map F hα hβ`: the map of classes induced by the continuous map `F`.
* `Published2.WhitneyClass.addPoint c`: the map `x ↦ x × {c}` from `Sym^d(S)` to `Sym^{d+1}(S)`.
* `Published2.WhitneyClass.timesPoint c hα hβ`: the map `φ ↦ φ × {c}`.
-/

noncomputable section

open Set HeegaardFloer

namespace Published2.WhitneyClass

section Map

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {Tα Tβ : Set X} {Tα' Tβ' : Set Y}
  {x y : X}

private theorem isWhitneyDisk_comp {F : C(X, Y)} (hα : MapsTo F Tα Tα') (hβ : MapsTo F Tβ Tβ')
    {u : C(Metric.closedBall (0 : ℂ) 1, X)} (hu : IsWhitneyDisk Tα Tβ x y u) :
    IsWhitneyDisk Tα' Tβ' (F x) (F y) (F.comp u) :=
  ⟨fun z hz => congrArg F (hu.1 z hz), fun z hz => congrArg F (hu.2.1 z hz),
    fun z h h' => hα (hu.2.2.1 z h h'), fun z h h' => hβ (hu.2.2.2 z h h')⟩

/-- The *induced map* `F_* : π₂(x, y) → π₂(F x, F y)` of homotopy classes of Whitney disks, for a
continuous map `F` that sends the subset `Tα` into `Tα'` and `Tβ` into `Tβ'`: the class of the disk
`u` goes to the class of `F ∘ u`.

See more: standard textbooks -/
def map (F : C(X, Y)) (hα : MapsTo F Tα Tα') (hβ : MapsTo F Tβ Tβ') :
    WhitneyClass Tα Tβ x y → WhitneyClass Tα' Tβ' (F x) (F y) :=
  Quot.map (fun u => ⟨F.comp u.1, isWhitneyDisk_comp hα hβ u.2⟩) fun _ _ ⟨H⟩ =>
    ⟨{ toHomotopy := (ContinuousMap.Homotopy.refl F).comp H.toHomotopy
       prop' := fun t => isWhitneyDisk_comp hα hβ (H.prop' t) }⟩

end Map

section AddPoint

variable {S : Type*} [TopologicalSpace S] {d : ℕ}

private theorem mk_cons (c : S) (p : Fin d → S) :
    SymmetricProductSpace.mk (Fin.cons c p) = Sym.cons c (SymmetricProductSpace.mk p) :=
  SymmetricProductSpace.ext <| by
    change _ = c ::ₘ SymmetricProductSpace.points (SymmetricProductSpace.mk p)
    rw [SymmetricProductSpace.points_mk, SymmetricProductSpace.points_mk, Multiset.cons_coe,
      List.ofFn_cons]

/-- The map `x ↦ x × {c}` from `Sym^d(S)` to `Sym^{d+1}(S)`, which adds the point `c` to an
unordered `d`-tuple of points of `S`.

See more: ozsvath-szabo-holomorphic-disks p.91
Convention: `S` is any space and `c` any point of it; if `c` is in the tuple already, its multiplicity grows by one. -/
def addPoint (c : S) : C(SymmetricProductSpace S d, SymmetricProductSpace S (d + 1)) where
  toFun x := Sym.cons c x
  continuous_toFun := SymmetricProductSpace.isQuotientMap_mk.continuous_iff.2 <|
    (SymmetricProductSpace.mk.continuous.comp
      (Continuous.finCons (A := fun _ => S) (continuous_const (y := c)) continuous_id)).congr
        (mk_cons c)

variable {Tα Tβ : Set (SymmetricProductSpace S d)} {Tα' Tβ' : Set (SymmetricProductSpace S (d + 1))}
  {x y : SymmetricProductSpace S d}

/-- The class `φ × {c}` of Whitney disks from `x × {c}` to `y × {c}`, for a class `φ` of Whitney
disks from `x` to `y`: it is represented by the product of a disk in the class `φ` with the constant
map to the point `c`.

See more: ozsvath-szabo-holomorphic-disks pp.91-92
Convention: any subsets of the two symmetric products are allowed if adding the point `c` carries those of `Sym^d(S)` into those of `Sym^{d+1}(S)`; in the stabilised diagram they are the tori `Tα`, `Tβ` and `Tα'`, `Tβ'`, and `c` is the point where the two new curves meet. -/
def timesPoint (c : S) (hα : MapsTo (addPoint c) Tα Tα') (hβ : MapsTo (addPoint c) Tβ Tβ') :
    WhitneyClass Tα Tβ x y → WhitneyClass Tα' Tβ' (addPoint c x) (addPoint c y) :=
  map (addPoint c) hα hβ

end AddPoint

end Published2.WhitneyClass
