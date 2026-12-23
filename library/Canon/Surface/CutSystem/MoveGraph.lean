/-
The complex of minimal cut systems of a surface and the cells of Hatcher and Thurston.
-/
import Canon.Combinatorics.WalkHomotopy
import Canon.Surface.CutSystem
import Canon.Surface.CutSystem.FullComplex

/-!
# The complex of minimal cut systems

The minimal cut systems of a connected surface, with or without boundary, make a graph: an edge
exchanges one curve for a curve that crosses it once.  Bakalov and Kirillov make this a complex with
the relations that hold in the complex of all cut systems, `FurtherNotions.CutComplex.fullComplex`.  On
a closed surface Hatcher and Thurston attach cells to the same graph along three kinds of closed
edge paths, here in the form of Wajnryb: triangles, squares and pentagons.

## Main definitions

* `FurtherNotions.CutComplex.MinimalSystem X g n`: the minimal cut systems.
* `Surface.CutSystem.moveGraph X g n`: the minimal cut systems, the moves and the relations.
* `Surface.CutSystem.cells X g`: the triangles, squares and pentagons.
-/

open Set Surface
open scoped Manifold ContDiff

namespace FurtherNotions.CutComplex

variable {X : Type*} [TopologicalSpace X]

/-- The cut system `t` of an e-surface is minimal, and `A` is the set of the isotopy classes of its
cuts. -/
def IsMinimalWith {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H X] [IsManifold I ∞ X]
    {Y : ESurface I X} (A : Set (CurveClass X)) (t : Y.CutSystem) : Prop :=
  t.IsMinimal ∧ ∃ (C : Set (Set X)) (hC : Y.IsCutSystem C), ESurface.CutSystem.mk C hC = t ∧
    A = {a | ∃ c ∈ C, ∃ hc, a = CurveClass.mk c hc}

variable (X) in
/-- The *minimal cut systems* of a connected surface of genus `g` with `n` boundary circles: the cut
systems without removable cuts, up to isotopy.  On a closed surface they are the cut systems of
Hatcher and Thurston.  On a surface with boundary such a system is given by the isotopy classes of
its cuts, which determine it; the surface is made an e-surface for this by some smooth structure and
orientation, no matter which.

See more: bakalov-kirillov-lego-teichmuller-game p.5 ; bakalov-kirillov-lego-teichmuller-game p.25
See more: A. Hatcher and W. Thurston, A presentation for the mapping class group of a closed orientable surface, Topology 19 (1980), 221-237, §1
Convention: for `n = 0` the type is `Surface.CutSystem X g` itself; for `n > 0` a system is the set of the isotopy classes of its cuts, in any e-surface with the underlying surface `X`; a space that is no surface of genus `g` with `n` boundary circles has none. -/
abbrev MinimalSystem (g : ℕ) : ℕ → Type _
  | 0 => CutSystem X g
  | n + 1 => {A : Set (CurveClass X) // IsOfType X g (n + 1) 0 ∧
      ∃ (_ : ChartedSpace (EuclideanHalfSpace 2) X) (_ : IsManifold (𝓡∂ 2) ∞ X)
        (Y : ESurface (𝓡∂ 2) X) (t : Y.CutSystem), IsMinimalWith A t}

/-- The isotopy classes of the curves of a minimal cut system. -/
def MinimalSystem.classes {g : ℕ} : {n : ℕ} → MinimalSystem X g n → Set (CurveClass X)
  | 0, s => CutSystem.curves s
  | _ + 1, s => s.1

end FurtherNotions.CutComplex

namespace Surface.CutSystem

open FurtherNotions.CutComplex

variable {X : Type*} [TopologicalSpace X] {g : ℕ}

variable (X g) in
/-- The **complex of minimal cut systems** of a surface of genus `g` with `n` boundary circles; for
`n = 0`, the default, the surface is closed.  The edges are the moves between minimal systems in the
complex of all cut systems, which exchange one curve for a curve that crosses it once.  On a closed
surface these are the simple moves of Hatcher and Thurston
(`FurtherNotions.CutComplex.isSBarMove_minimalEquiv_iff`).  The two-cells are the relations that hold in
the complex of all cut systems: a closed path bounds a two-cell when it is contractible there.  The
surface is made an e-surface for this by some smooth structure and orientation, no matter which, as
cuts and isotopies are topological.

See more: bakalov-kirillov-lego-teichmuller-game p.25
See more: standard textbooks
See more: A. Hatcher and W. Thurston, A presentation for the mapping class group of a closed orientable surface, Topology 19 (1980), 221-237, §1
Convention: connected surface of genus `g` with `n` boundary circles, `n = 0` if left out; a move's curves meet once: not the graph of a handlebody with disjoint meridians. -/
def moveGraph (n : ℕ := 0) : TwoComplex (MinimalSystem X g n) where
  toSimpleGraph := match n with
    | 0 => ⟨IsSimpleMove, ⟨fun _ _ h => h.symm⟩, ⟨not_isSimpleMove_self⟩⟩
    | _ + 1 => .fromRel fun A B =>
      ∃ (_ : ChartedSpace (EuclideanHalfSpace 2) X) (_ : IsManifold (𝓡∂ 2) ∞ X)
        (Y : ESurface (𝓡∂ 2) X) (s t : Y.CutSystem),
        IsMinimalWith A.1 s ∧ IsMinimalWith B.1 t ∧ (fullComplex Y).Adj s t
  cells _ := {p | ∃ (_ : ChartedSpace (EuclideanHalfSpace 2) X) (_ : IsManifold (𝓡∂ 2) ∞ X)
    (Y : ESurface (𝓡∂ 2) X) (t : Y.CutSystem) (q : (fullComplex Y).Walk t t),
    List.Forall₂ (fun s => IsMinimalWith s.classes) p.support q.support ∧
      SimpleGraph.WalkHomotopic (fullComplex Y).cells q .nil}

variable (X g) in
/-- The closed edge paths along which Hatcher and Thurston attach the two-cells of the complex of
cut systems: those running once round a triangle, a square or a pentagon, in either sense and from
any of its vertices.  The edges of this complex are the simple moves.  They make up the graph of
`moveGraph X g` too, whose own two-cells are the relations among all cut systems.

See more: standard textbooks
See more: Wajnryb, An elementary approach to the mapping class group of a surface, arXiv:math/9912248,
Section 2, (C3)–(C5) (after Wajnryb, 1983)
See more: A. Hatcher and W. Thurston, A presentation for the mapping class group of a closed orientable surface, Topology 19 (1980), 221-237, §1
Convention: Hatcher and Thurston's cells in Wajnryb's form: triangles, squares and pentagons of moves between curves meeting once. Harer's form, in Bakalov and Kirillov, has hexagons in place of the pentagons; the two are equivalent: the same vertices and edges, and the same closed paths are null-homotopic. In full: the two-cells are Hatcher and Thurston's in Wajnryb's form: triangles, squares and pentagons of moves between curves meeting once; sources differ here, Harer's equivalent complex (in Bakalov and Kirillov) having hexagons in place of pentagons on the same graph, and that variant is not meant. -/
def cells (s : CutSystem X g) : Set (SimpleGraph.Walk
    { Adj := IsSimpleMove
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨not_isSimpleMove_self⟩ } s s) :=
  {p | (∃ t u, IsTriangle s t u ∧ p.support = [s, t, u, s]) ∨
    (∃ t u v, IsSquare s t u v ∧ p.support = [s, t, u, v, s]) ∨
    ∃ w : Fin 5 → CutSystem X g, IsPentagon w ∧ w 0 = s ∧
      p.support = List.ofFn w ++ [s]}

end Surface.CutSystem
