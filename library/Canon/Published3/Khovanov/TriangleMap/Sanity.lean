/-
Tests for Khovanov's isomorphism of the third Reidemeister move.
-/
import Canon.Published3.Khovanov.TriangleMap
import Canon.Lemmas.Links3.Khovanov.TriangleHomology

/-!
# Tests for `Published3.Khovanov.triangleMap`

* The map has the source's value on a chain `v + β v + w`.
* It sends cycles to cycles of the same height and degree and induces an isomorphism in homology.
* The example is a diagram with three crossings, the trefoil diagram with one crossing changed.  Its
  top strand slides across the crossing of the two others, and the new diagram has three curls.  The
  image of a chain is computed there.
-/

namespace Published3.Khovanov.TriangleMapSanity

open Diagram Diagram.Example KhovanovB

section General

variable {R : Type*} [CommRing R] {D D' : PD} {a b c : D.Crossing} {x y z : D.Dart}
  {e : D.Crossing ≃ D'.Crossing} {r : D.Crossing → ZMod 4} {Ψ : D.Dart → D'.Dart}
  (h : IsTriangle D D' a b c x y z e r Ψ)

/-- Value. A chain `v` over the states with the smoothings `1`, `0`, `0` at `a`, `b`, `c` and a
chain `w` over those with the `1`-smoothing at `c` give a chain `v + β v + w` of the domain, and
its image is `J v + β' (J v) + J w`. -/
theorem triangleMap_apply {v w : EnhancedState D → R}
    (hv : ∀ S, v S ≠ 0 → S.state a = true ∧ S.state b = false ∧ S.state c = false)
    (hw : ∀ S, w S ≠ 0 → S.state c = true) (J : (EnhancedState D → R) →ₗ[R] (EnhancedState D' → R))
    (hJ : J = StatementNotions.triangleIdentification R h.fst_x h.fst_y_z h.isOver_x h.isOver_y
      h.isOver_z rfl rfl rfl h.isOmega3At) :
    ∃ hu, triangleMap R h ⟨v + splitOff R D a x false (edgeMap R D b v) + w, hu⟩ =
      J v + splitOff R D' (e a) (e b, x.2 + 2 + r b) false (edgeMap R D' (e b) (J v)) + J w :=
  Published3.Khovanov.triangleMap_apply h hv hw J hJ

/-- Law. The isomorphism of subcomplexes sends cycles to cycles of the same height and degree, and
it induces an isomorphism of the homology of `D` with that of `D'`: every class of `D` contains a
cycle of the domain. -/
theorem exists_homology_equiv (i j : ℤ) :
    ∃ f : bracketHomology R D i j ≃ₗ[R] bracketHomology R D' i j,
      (∀ (u : (triangleMap R h).domain)
        (hu : u.1 ∈ LinearMap.ker (differential R D) ⊓ bracketPiece R D i j), ∃ hu',
          f (Submodule.Quotient.mk ⟨u, hu⟩) = Submodule.Quotient.mk ⟨triangleMap R h u, hu'⟩) ∧
      ∀ q : bracketHomology R D i j, ∃ (u : (triangleMap R h).domain)
        (hu : u.1 ∈ LinearMap.ker (differential R D) ⊓ bracketPiece R D i j),
          Submodule.Quotient.mk ⟨u, hu⟩ = q :=
  exists_homologyEquiv_triangleMap h i j

end General

/-! ### The example -/

/-- The trefoil diagram with one crossing changed. -/
def source : PD :=
  ⟨3, trefoilEdge, trefoilEdge_edge, trefoilEdge_ne,
    PD.overOfOdd ![false, true, false], PD.overOfOdd_rot _, 0⟩

/-- The arcs of the diagram after the move. -/
def targetEdge : Fin 3 × ZMod 4 → Fin 3 × ZMod 4
  | (0, 0) => (1, 3)
  | (0, 1) => (0, 2)
  | (0, 2) => (0, 1)
  | (0, 3) => (2, 0)
  | (1, 0) => (2, 3)
  | (1, 1) => (1, 2)
  | (1, 2) => (1, 1)
  | (1, 3) => (0, 0)
  | (2, 0) => (0, 3)
  | (2, 1) => (2, 2)
  | (2, 2) => (2, 1)
  | (2, 3) => (1, 0)

/-- The diagram after the move, with a curl at every crossing. -/
def target : PD where
  numCrossings := 3
  edge := targetEdge
  isOver := PD.overOfOdd ![true, false, false]
  isOver_rot := PD.overOfOdd_rot _
  loops := 0
  planar := ⟨by decide⟩

/-- The table of `ends`. -/
def endsTable : Fin 3 × ZMod 4 → Fin 3 × ZMod 4
  | (0, 0) => (2, 1)
  | (0, 1) => (0, 0)
  | (0, 2) => (2, 3)
  | (0, 3) => (0, 2)
  | (1, 0) => (1, 1)
  | (1, 1) => (2, 0)
  | (1, 2) => (1, 3)
  | (1, 3) => (2, 2)
  | (2, 0) => (0, 1)
  | (2, 1) => (1, 0)
  | (2, 2) => (0, 3)
  | (2, 3) => (1, 2)

/-- The ends of the arcs of `target` that the ends of the arcs of `source` become. -/
def ends : source.Dart → target.Dart := endsTable

/-- The diagram `target` is `source` after the third move at the triangle with corners `(1, 1)`,
`(0, 1)` and `(2, 1)`. -/
theorem isOmega3At : source.IsOmega3At target ((1 : Fin 3), (1 : ZMod 4))
    ((0 : Fin 3), (1 : ZMod 4)) ((2 : Fin 3), (1 : ZMod 4))
    (Equiv.swap (0 : Fin 3) (1 : Fin 3)) (fun _ => 0) ends :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, rfl⟩

/-- The move is in Khovanov's configuration. -/
theorem isTriangle : IsTriangle source target (0 : Fin 3) (1 : Fin 3) (2 : Fin 3)
    ((1 : Fin 3), (1 : ZMod 4)) ((0 : Fin 3), (1 : ZMod 4)) ((2 : Fin 3), (1 : ZMod 4))
    (Equiv.swap (0 : Fin 3) (1 : Fin 3)) (fun _ => 0) ends :=
  ⟨isOmega3At, rfl, .inl ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, by decide⟩

/-- A chain of `source`: the sum of the enhanced state with the smoothings `1`, `0`, `0` in which
the circle through the dart `(0, 0)` has the label `1` and the other one the label `x`, and the
enhanced state with the smoothings `0`, `1`, `0` in which the small circle in the place of the
triangle, through the dart `(0, 1)`, has the label `1` and the other circle the label `x`. -/
def chain (S : EnhancedState source) : ℤ :=
  match S.state (0 : Fin 3), S.state (1 : Fin 3), S.state (2 : Fin 3),
      S.label (source.dartCircle S.state ((0 : Fin 3), (0 : ZMod 4))),
      S.label (source.dartCircle S.state ((0 : Fin 3), (2 : ZMod 4))) with
  | true, false, false, false, true => 1
  | false, true, false, true, false => 1
  | _, _, _, _, _ => 0

set_option maxRecDepth 100000 in
/-- The chain lies in the domain of the isomorphism. -/
theorem chain_mem : chain ∈ (triangleMap ℤ isTriangle).domain := by
  refine ⟨chain, funext fun S => ?_⟩
  revert S
  decide +kernel

set_option maxRecDepth 100000 in
/-- Value. The image of the chain is the sum of two enhanced states.  The first one has the
smoothings `0`, `1`, `0`, the label `1` on the circle of the curl at the crossing `2` and the
label `x` on the other circle.  The second one has the smoothings `1`, `0`, `0`, the label `1` on
the circle of the same curl and on the small circle in the place of the triangle, and the label
`x` on the circles of the two other curls. -/
theorem triangleMap_chain : ∀ S : EnhancedState target,
    triangleMap ℤ isTriangle ⟨chain, chain_mem⟩ S =
      match S.state (0 : Fin 3), S.state (1 : Fin 3), S.state (2 : Fin 3),
          S.label (target.dartCircle S.state ((2 : Fin 3), (1 : ZMod 4))),
          S.label (target.dartCircle S.state ((0 : Fin 3), (0 : ZMod 4))),
          S.label (target.dartCircle S.state ((0 : Fin 3), (1 : ZMod 4))),
          S.label (target.dartCircle S.state ((1 : Fin 3), (1 : ZMod 4))) with
      | false, true, false, false, true, _, _ => 1
      | true, false, false, false, false, true, true => 1
      | _, _, _, _, _, _, _ => 0 := by
  decide +kernel

end Published3.Khovanov.TriangleMapSanity
