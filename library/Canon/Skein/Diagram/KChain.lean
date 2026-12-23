/-
Turns, weak chains and chains of a curve diagram on a marked surface.
-/
import Canon.Skein.Diagram.Taut

/-!
# Turns, weak `k`-chains and `k`-chains of a curve diagram

A curve diagram `D = (X, φ)` on a marked surface is cut by its crossings and by the ends of its
arcs into segments.  A chain of `D` is a closed circuit of segments: each segment ends over the
point of the surface over which the next one starts, and where two consecutive segments meet at
a marked point the chain remembers how to pass from the first to the second near that point.
This datum is a turn.

## Main definitions

* `CurveDiagram.WeakSegment.Turn σ τ e₁ e₂`: the turns from `σ` to `τ` at the point where the
  chosen endpoints of the two weak segments meet.  A turn is a class of arcs in a small punctured
  neighbourhood of that point; the terms of the helper `CurveDiagram.WeakSegment.TurnArc` are
  these arcs and `CurveDiagram.WeakSegment.TurnArc.Slides` is the relation that generates the
  classes.
* `CurveDiagram.WeakKChain D k`: the weak `k`-chains of `D`.
* `CurveDiagram.KChain D k`: the `k`-chains of `D`, the weak `k`-chains made of pairwise
  disjoint segments.
-/

open Set Topology

namespace CurveDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] {P : Finset S} (D : CurveDiagram I S P)

/-- The stretch of the component `c` of the curve diagram `D` between the parameters `s` and
`t`, as a path of the surface from the point of parameter `s` to the point of parameter `t`, run
at constant speed in the parameter. -/
noncomputable def strandPath (c : Fin D.nA ⊕ Fin D.nL) (s t : ℝ) :
    Path (D.curve c s) (D.curve c t) where
  toFun x := D.curve c (s + x * (t - s))
  continuous_toFun := by fun_prop
  source' := by simp only [Icc.coe_zero, zero_mul, add_zero]
  target' := by simp only [Icc.coe_one, one_mul, add_sub_cancel]

variable {D}

namespace WeakSegment

/-- The parameter of an endpoint of the weak segment `σ`: of its start for `false`, of its end
for `true`. -/
def endpoint (σ : D.WeakSegment) : Bool → ℝ
  | false => σ.src
  | true => σ.tgt

/-- The conditions for a path `arc` to represent a turn from the weak segment `σ` to the weak
segment `τ` at the point `p` of the surface where the endpoint `e₁` of `σ` and the endpoint `e₂`
of `τ` meet.  The set `nhd` is a closed disc, a neighbourhood of `p`, and contains no marked
point other than `p`; the two chosen endpoints lie over the one point `p`; the parameters `fst`
and `snd` are those of a point of `σ` and of a point of `τ`, other than the chosen endpoints,
from which the two segments stay in the disc until they reach `p`; and the path, which leads
from the first of these points to the second, lies in the disc, away from the marked points. -/
def IsTurnArc (σ τ : D.WeakSegment) (e₁ e₂ : Bool) (nhd : Set S) (fst snd : ℝ)
    (arc : Path (D.curve σ.comp fst) (D.curve τ.comp snd)) : Prop :=
  IsClosedDisc S nhd ∧ nhd ∈ 𝓝 (D.curve σ.comp (σ.endpoint e₁)) ∧
    ↑P ∩ nhd ⊆ {D.curve σ.comp (σ.endpoint e₁)} ∧
    D.curve τ.comp (τ.endpoint e₂) = D.curve σ.comp (σ.endpoint e₁) ∧
    fst ∈ uIcc σ.src σ.tgt \ {σ.endpoint e₁} ∧ snd ∈ uIcc τ.src τ.tgt \ {τ.endpoint e₂} ∧
    D.curve σ.comp '' uIcc fst (σ.endpoint e₁) ⊆ nhd ∧
    D.curve τ.comp '' uIcc (τ.endpoint e₂) snd ⊆ nhd ∧ range arc ⊆ nhd \ ↑P

/-- The arcs that represent the turns from the weak segment `σ` to the weak segment `τ` at the
point where the endpoint `e₁` of `σ` and the endpoint `e₂` of `τ` meet: a neighbourhood, the
parameters of a point of `σ` and of a point of `τ`, and a path from the first point to the
second, subject to `CurveDiagram.WeakSegment.IsTurnArc`. -/
def TurnArc (σ τ : D.WeakSegment) (e₁ e₂ : Bool) : Type _ :=
  Σ (nhd : Set S) (fst snd : ℝ),
    {arc : Path (D.curve σ.comp fst) (D.curve τ.comp snd) // IsTurnArc σ τ e₁ e₂ nhd fst snd arc}

namespace TurnArc

variable {σ τ : D.WeakSegment} {e₁ e₂ : Bool}

/-- The neighbourhood of the meeting point in which the arc lies. -/
def nhd (T : σ.TurnArc τ e₁ e₂) : Set S :=
  T.1

/-- The parameter of the point of `σ` at which the arc starts. -/
def fst (T : σ.TurnArc τ e₁ e₂) : ℝ :=
  T.2.1

/-- The parameter of the point of `τ` at which the arc ends. -/
def snd (T : σ.TurnArc τ e₁ e₂) : ℝ :=
  T.2.2.1

/-- The arc, a path from the point of `σ` to the point of `τ`. -/
def arc (T : σ.TurnArc τ e₁ e₂) : Path (D.curve σ.comp T.fst) (D.curve τ.comp T.snd) :=
  T.2.2.2.1

/-- The arc with the given neighbourhood, ends and path. -/
def mk (nhd : Set S) (fst snd : ℝ) (arc : Path (D.curve σ.comp fst) (D.curve τ.comp snd))
    (h : IsTurnArc σ τ e₁ e₂ nhd fst snd arc) : σ.TurnArc τ e₁ e₂ :=
  ⟨nhd, fst, snd, arc, h⟩

/-- The data of an arc satisfy the conditions on an arc. -/
theorem isTurnArc (T : σ.TurnArc τ e₁ e₂) : IsTurnArc σ τ e₁ e₂ T.nhd T.fst T.snd T.arc :=
  T.2.2.2.2

/-- The neighbourhood of an arc is a closed disc. -/
theorem isClosedDisc (T : σ.TurnArc τ e₁ e₂) : IsClosedDisc S T.nhd :=
  T.isTurnArc.1

/-- The neighbourhood of an arc is a neighbourhood of the point where the two endpoints meet. -/
theorem mem_nhds (T : σ.TurnArc τ e₁ e₂) : T.nhd ∈ 𝓝 (D.curve σ.comp (σ.endpoint e₁)) :=
  T.isTurnArc.2.1

/-- The neighbourhood of an arc contains no marked point other than the meeting point. -/
theorem inter_marks (T : σ.TurnArc τ e₁ e₂) :
    ↑P ∩ T.nhd ⊆ {D.curve σ.comp (σ.endpoint e₁)} :=
  T.isTurnArc.2.2.1

/-- Where there is an arc, the chosen endpoints of the two weak segments lie over one point. -/
theorem endpoint_eq (T : σ.TurnArc τ e₁ e₂) :
    D.curve τ.comp (τ.endpoint e₂) = D.curve σ.comp (σ.endpoint e₁) :=
  T.isTurnArc.2.2.2.1

/-- An arc starts at a point of `σ` other than the chosen endpoint. -/
theorem fst_mem (T : σ.TurnArc τ e₁ e₂) : T.fst ∈ uIcc σ.src σ.tgt \ {σ.endpoint e₁} :=
  T.isTurnArc.2.2.2.2.1

/-- An arc ends at a point of `τ` other than the chosen endpoint. -/
theorem snd_mem (T : σ.TurnArc τ e₁ e₂) : T.snd ∈ uIcc τ.src τ.tgt \ {τ.endpoint e₂} :=
  T.isTurnArc.2.2.2.2.2.1

/-- From the start of an arc to its endpoint, `σ` stays in the neighbourhood. -/
theorem tail_fst (T : σ.TurnArc τ e₁ e₂) :
    D.curve σ.comp '' uIcc T.fst (σ.endpoint e₁) ⊆ T.nhd :=
  T.isTurnArc.2.2.2.2.2.2.1

/-- From its endpoint to the end of an arc, `τ` stays in the neighbourhood. -/
theorem tail_snd (T : σ.TurnArc τ e₁ e₂) :
    D.curve τ.comp '' uIcc (τ.endpoint e₂) T.snd ⊆ T.nhd :=
  T.isTurnArc.2.2.2.2.2.2.2.1

/-- An arc lies in its neighbourhood, away from the marked points. -/
theorem range_arc (T : σ.TurnArc τ e₁ e₂) : range T.arc ⊆ T.nhd \ ↑P :=
  T.isTurnArc.2.2.2.2.2.2.2.2

end TurnArc

/-- The arc `T'` is obtained from the arc `T` by one move.  The disc of `T'` lies in the disc of
`T`, and inside the disc of `T`, away from the marked points and with fixed ends, the arc of `T`
can be deformed into the path that follows `σ` from the start of the arc of `T` to the start of
the arc of `T'`, then the arc of `T'`, then `τ` back to the end of the arc of `T`.  One move
shrinks the neighbourhood, deforms the arc and slides its two ends along the segments. -/
def TurnArc.Slides {σ τ : D.WeakSegment} {e₁ e₂ : Bool} (T T' : σ.TurnArc τ e₁ e₂) : Prop :=
  T'.nhd ⊆ T.nhd ∧ ∃ F : Path.Homotopy T.arc ((D.strandPath σ.comp T.fst T'.fst).trans
    (T'.arc.trans (D.strandPath τ.comp T'.snd T.snd))), ∀ x, F x ∈ T.nhd \ ↑P

/-- The turns from the weak segment `σ` to the weak segment `τ` of a curve diagram at the point
`p` where the endpoint `e₁` of `σ` and the endpoint `e₂` of `τ` meet (`false` is the start of a
segment and `true` its end).  A turn is a homotopy class of arcs which lead from `σ` to `τ`
inside a small neighbourhood of `p` with `p` taken out.  The arcs are the terms of
`CurveDiagram.WeakSegment.TurnArc`, each with its own neighbourhood, a closed disc around `p`
that contains no other marked point, and two arcs are in one class when the moves
`CurveDiagram.WeakSegment.TurnArc.Slides` and their inverses lead from one to the other.

See more: thurston-positive-basis-skein p.2
See more: thurston-positive-basis-skein p.2
Convention: segments may be weak segments; at a point `p` that is not marked, where the source defines no turn, the arcs are taken in the whole neighbourhood. -/
def Turn (σ τ : D.WeakSegment) (e₁ e₂ : Bool) : Type _ :=
  Quot (TurnArc.Slides (σ := σ) (τ := τ) (e₁ := e₁) (e₂ := e₂))

end WeakSegment

variable (D)

/-- A weak `k`-chain of the curve diagram `D`, for `k ≥ 1`: weak segments `seg 0`, …,
`seg (k - 1)` of `D`, each run from its start to its end, such that the end of each of them and
the start of the next one lie over one point of the surface, the indices being read modulo `k`,
together with the choice of a turn from `seg i` to the next weak segment for each `i` for which
that point is a marked point.  Nothing is asked of the way in which the weak segments overlap in
the source `X` of the diagram.  A weak `0`-chain is a circle component of `D`.

See more: thurston-positive-basis-skein p.2
See more: thurston-positive-basis-skein p.2
Convention: for `k = 0`, which the page leaves out, a weak chain is a circle component of the diagram, as for chains. -/
structure WeakKChain (k : ℕ) where
  /-- The weak segments of the chain, in their cyclic order. -/
  seg : Fin k → D.WeakSegment
  /-- The circle component that a `0`-chain is. -/
  loop : k = 0 → Fin D.nL
  junction : ∀ i, D.curve (seg i).comp (seg i).tgt =
    D.curve (seg (finRotate k i)).comp (seg (finRotate k i)).src
  /-- The chosen turn from a weak segment to the next one, where they meet at a marked point. -/
  turn : ∀ i, D.curve (seg i).comp (seg i).tgt ∈ P →
    (seg i).Turn (seg (finRotate k i)) true false

/-- A `k`-chain of the curve diagram `D`, for `k ≥ 1`: segments `seg 0`, …, `seg (k - 1)` of
`D`, pairwise disjoint in the source `X` of the diagram, such that the end of each of them and
the start of the next one lie over one point of the surface, the indices being read modulo `k`,
together with the choice of a turn from `seg i` to the next segment for each `i` for which that
point is a marked point.  A `0`-chain is a circle component of `D`.  The segments are the weak
segments that are embedded intervals of `X`, that is, those which run less than once round a
circle.

See more: thurston-positive-basis-skein p.2
See more: thurston-positive-basis-skein p.2 -/
structure KChain (k : ℕ) extends D.WeakKChain k where
  isSegment : ∀ i, (seg i).IsSegment
  disjoint : Pairwise fun i j ↦ (seg i).IsDisjoint (seg j)

end CurveDiagram
