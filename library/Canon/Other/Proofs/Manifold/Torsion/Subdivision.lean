import Canon.Other.Proofs.Manifold.Torsion.CellularComplex

/-!
# Cellular subdivisions

A cellular subdivision of a CW complex is a second CW structure on the same space in which every
open cell lies in an open cell of the first structure.

## Main definitions

* `CellularSubdivision`: a finite cellular subdivision.
* `CellularSubdivision.Space`: the underlying space with the finer cell structure.
* `CellularSubdivision.carrier`: the old cell that contains a given new one.
-/

noncomputable section

namespace Canon

open Metric Topology Set

/-- A synonym of a space, on which a given CW structure replaces any other. -/
def WithCW {X : Type} [TopologicalSpace X] (_cw : CWComplex (univ : Set X)) : Type :=
  X

instance {X : Type} [TopologicalSpace X] (cw : CWComplex (univ : Set X)) :
    TopologicalSpace (WithCW cw) :=
  inferInstanceAs (TopologicalSpace X)

instance {X : Type} [TopologicalSpace X] (cw : CWComplex (univ : Set X)) :
    CWComplex (univ : Set (WithCW cw)) :=
  cw

/-- A finite cellular subdivision of a CW complex: a second CW structure on the same space, with
finitely many cells, each open cell of which is contained in an open cell of the given structure.


-/
structure CellularSubdivision (X : Type) [TopologicalSpace X]
    [C : CWComplex (univ : Set X)] where
  /-- The finer cell structure. -/
  cw : CWComplex (univ : Set X)
  /-- The finer structure has finitely many cells. -/
  finite : Finite (Σ n, cw.cell n)
  /-- Every open cell of the finer structure lies in an open cell of the given one. -/
  exists_openCell_subset : ∀ n (b : cw.cell n), ∃ a : Σ m, C.cell m,
    cw.map n b '' ball 0 1 ⊆ C.map a.1 a.2 '' ball 0 1

namespace CellularSubdivision

variable {X : Type} [TopologicalSpace X] [CWComplex (univ : Set X)]

/-- The subdivided complex of a cellular subdivision: the underlying space, carrying the finer
cell structure. It is the space itself, so that its homology, fundamental group and orientations
are those of the space.

-/
def Space (X' : CellularSubdivision X) : Type :=
  WithCW X'.cw

variable (X' : CellularSubdivision X)

instance : TopologicalSpace X'.Space :=
  inferInstanceAs (TopologicalSpace X)

instance [T2Space X] : T2Space X'.Space :=
  inferInstanceAs (T2Space X)

instance [PathConnectedSpace X] : PathConnectedSpace X'.Space :=
  inferInstanceAs (PathConnectedSpace X)

instance [ConnectedSpace X] : ConnectedSpace X'.Space :=
  inferInstanceAs (ConnectedSpace X)

instance : CWComplex (univ : Set X'.Space) :=
  inferInstanceAs (CWComplex (univ : Set (WithCW _)))

/-- The subdivided complex is finite. -/
theorem finite_space : RelCWComplex.Finite (univ : Set X'.Space) :=
  RelCWComplex.finite_of_finite_cells X'.finite

instance : RelCWComplex.Finite (univ : Set X'.Space) :=
  X'.finite_space

/-- The cell of the given structure whose open cell contains a given cell of the subdivision. -/
def carrier (b : Σ n, Cell X'.Space n) : Σ m, Cell X m :=
  (X'.exists_openCell_subset b.1 b.2).choose

/-- An open cell of the subdivision lies in the open cell of its carrier. -/
theorem openCell_subset (b : Σ n, Cell X'.Space n) :
    RelCWComplex.openCell (X := X'.Space) (C := univ) b.1 b.2 ⊆
      RelCWComplex.openCell (X := X) (C := univ) (X'.carrier b).1 (X'.carrier b).2 :=
  (X'.exists_openCell_subset b.1 b.2).choose_spec

/-- The carrier is the only cell whose open cell meets that of the subdivision. -/
theorem carrier_eq {b : Σ n, Cell X'.Space n} {a : Σ m, Cell X m} {p : X}
    (hb : p ∈ RelCWComplex.openCell (X := X'.Space) (C := univ) b.1 b.2)
    (ha : p ∈ RelCWComplex.openCell (X := X) (C := univ) a.1 a.2) : X'.carrier b = a :=
  RelCWComplex.eq_of_not_disjoint_openCell (X := X) (C := univ) fun hd => hd.le_bot ⟨X'.openCell_subset b hb, ha⟩

end CellularSubdivision

end Canon
