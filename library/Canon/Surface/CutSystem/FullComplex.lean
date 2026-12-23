/-
The complexes of all cut systems of an extended surface.
-/
import Canon.Surface.Basic
import Canon.Surface.CrossOnce
import Canon.Surface.CutSystem.TwoComplex
import Canon.Surface.ESurfaceCutSystem
import Canon.Surface.PieceChart

/-!
# The complexes of all cut systems

Bakalov and Kirillov make a complex `C(Σ)` of the cut systems of an e-surface, minimal or not.  Two
moves join them: an F̄-move removes a cut, and an S̄-move exchanges two curves that cross once, in a
torus with one hole that the other cuts cut out.  The two-cells are relations among the moves.

In a torus with more holes such an exchange is a composite of moves, the generalised S̄-move.  The
complex `C̃(Σ)` has these composites as further edges, and their definitions as further two-cells.

## Main definitions

* `Supplements.CutComplex.IsMove I C C'`: the moves of families of cuts.
* `Supplements.CutComplex.relations I S`: the relations.
* `Supplements.cutComplex X`: the complex `C(Σ)` of the e-surface `X`.
* `FurtherNotions.CutComplex.fullComplex X`: the complex `C̃(Σ)`.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S]

open Surface

namespace FurtherNotions.CutComplex

/-- The curves of the family `D` cut the surface into two parts, which contain the curves of `A` and
of `B`. -/
def Separates (D A B : Set (Set S)) : Prop :=
  ∃ U V : Set S, IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧ U ∪ V = (⋃₀ D)ᶜ ∧ ⋃₀ A ⊆ U ∧ ⋃₀ B ⊆ V

variable [ChartedSpace H S]

variable (I) in
/-- The curves of the family `D` cut out of the surface a torus with `k` holes, `U`, whose holes are
boundary circles of the surface and sides of curves of `D`. -/
def IsHoledTorus (D : Set (Set S)) (U : Set S) (k : ℕ) : Prop :=
  IsCutComponent I D U ∧ IsOfType U 1 0 k

end FurtherNotions.CutComplex

open FurtherNotions.CutComplex

variable [ChartedSpace H S]

namespace Supplements.CutComplex

variable (I) in
/-- A family of cuts turns into another by an *F̄-move*, which removes a cut, or by an *S̄-move*,
which exchanges a cut for a curve that crosses it once, in a torus with one hole that the other cuts
cut out. -/
def IsMove (C C' : Set (Set S)) : Prop :=
  ∃ (D : Set (Set S)) (c : Set S), C = D ∪ {c} ∧ (C' = D ∨ ∃ (U c' : Set S),
    IsHoledTorus I D U 1 ∧ c ∪ c' ⊆ U ∧ CrossOnce c c' ∧ C' = D ∪ {c'})

variable (I) in
/-- The curves `c` and `d` cross once, and the curve `e`, together with the family `D`, cuts off a
torus with one hole around them.  The *generalised S̄-move* from `D ∪ {c}` to `D ∪ {d}` adds `e`,
exchanges `c` for `d` there, and removes `e`. -/
def IsEnclosedBy (D : Set (Set S)) (c d e : Set S) : Prop :=
  CrossOnce c d ∧ ∃ U, IsHoledTorus I (D ∪ {e}) U 1 ∧ e ⊆ closure U ∧ c ∪ d ⊆ U

variable (I S) in
/-- The *relations* among the moves.  A relation is a closed path, given by the families of cuts
that it passes; the cuts of the family `D` stay, and cut out the piece where the relation takes
place.

* Associativity of cut removal: two cuts are removed in either order.
* Inverse for S̄: a cut is exchanged for another one, and back.
* Relation between S̄ and F̄: in a torus with two holes the cut `c` becomes `d` when `d` is added
  and `c` removed, and also by two generalised S̄-moves, by way of a curve `e` that crosses both.
* Triangle relation for S̄: in a torus with one hole three cuts that cross each other once are
  exchanged in turn.
* Commutativity of disjoint union: moves in different parts of the surface are made in either
  order. -/
def relations : Set (List (Set (Set S))) :=
  {l | ∃ (D : Set (Set S)) (c d : Set S), l = [D ∪ {c, d}, D ∪ {d}, D, D ∪ {c}]} ∪
  {l | ∃ (D : Set (Set S)) (U c d : Set S), IsHoledTorus I D U 1 ∧ c ∪ d ⊆ U ∧ CrossOnce c d ∧
    l = [D ∪ {c}, D ∪ {d}]} ∪
  {l | ∃ (D : Set (Set S)) (U c d e x y : Set S), IsHoledTorus I D U 2 ∧ c ∪ d ∪ e ⊆ U ∧
    Disjoint c d ∧ IsEnclosedBy I D c e x ∧ IsEnclosedBy I D d e y ∧
      l = [D ∪ {c}, D ∪ {c, d}, D ∪ {d}, D ∪ {d, y}, D ∪ {e, y}, D ∪ {e}, D ∪ {e, x},
        D ∪ {c, x}]} ∪
  {l | ∃ (D : Set (Set S)) (U c d e : Set S), IsHoledTorus I D U 1 ∧ c ∪ d ∪ e ⊆ U ∧
    CrossOnce c d ∧ CrossOnce d e ∧ CrossOnce e c ∧ l = [D ∪ {c}, D ∪ {d}, D ∪ {e}]} ∪
  {l | ∃ D A A' B B' : Set (Set S), IsMove I (D ∪ A ∪ B) (D ∪ A' ∪ B) ∧
    IsMove I (D ∪ A ∪ B) (D ∪ A ∪ B') ∧ Separates D (A ∪ A') (B ∪ B') ∧
      l = [D ∪ A ∪ B, D ∪ A' ∪ B, D ∪ A' ∪ B', D ∪ A ∪ B']}

end Supplements.CutComplex

variable [IsManifold I ∞ S]

open Supplements.CutComplex

/-- The **complex `C(Σ)` of cut systems** of an e-surface.  Its vertices are all cut systems up to
isotopy, its edges the F̄-moves and the S̄-moves, and its two-cells lie along the relations.

See more: bakalov-kirillov-lego-teichmuller-game p.22
See more: bakalov-kirillov-lego-teichmuller-game p.23
Convention: edges are undirected, and moves between the same two cut systems make one edge. -/
def Supplements.cutComplex (X : ESurface I S) : TwoComplex X.CutSystem where
  toSimpleGraph := .fromRel fun s t => ∃ C C' : {C // X.IsCutSystem C},
    IsMove I C.1 C'.1 ∧ ESurface.CutSystem.mk C.1 C.2 = s ∧ ESurface.CutSystem.mk C'.1 C'.2 = t
  cells s := {p | ∃ l : List {C // X.IsCutSystem C}, l.map Subtype.val ∈ relations I S ∧
    p.support = l.map (fun C => ESurface.CutSystem.mk C.1 C.2) ++ [s]}

/-- The **complex `C̃(Σ)` of cut systems** of an e-surface: the complex `C(Σ)` with the generalised
S̄-moves as further edges, which exchange a cut for any curve that crosses it once and meets no
other cut, and with the definitions of these moves as further two-cells.

See more: bakalov-kirillov-lego-teichmuller-game p.22
See more: bakalov-kirillov-lego-teichmuller-game p.23
Convention: the complex in which the generalised S̄-moves are edges; edges are undirected, and moves between the same two cut systems make one edge. -/
def FurtherNotions.CutComplex.fullComplex (X : ESurface I S) : TwoComplex X.CutSystem where
  toSimpleGraph := (Supplements.cutComplex X).toSimpleGraph ⊔ .fromRel fun s t =>
    ∃ (D : Set (Set S)) (c d : Set S) (h : X.IsCutSystem (D ∪ {c}))
      (h' : X.IsCutSystem (D ∪ {d})), CrossOnce c d ∧ ESurface.CutSystem.mk _ h = s ∧
        ESurface.CutSystem.mk _ h' = t
  cells s := SimpleGraph.Walk.mapLe le_sup_left '' (Supplements.cutComplex X).cells s ∪
    {p | ∃ (D : Set (Set S)) (c d e : Set S) (l : List {C // X.IsCutSystem C}),
      IsEnclosedBy I D c d e ∧ l.map Subtype.val = [D ∪ {c}, D ∪ {c, e}, D ∪ {d, e}, D ∪ {d}] ∧
        p.support = l.map (fun C => ESurface.CutSystem.mk C.1 C.2) ++ [s]}
