import Canon.Topology.Knot.Khovanov.Diagram

namespace Khovanov

/-- `C ∩ K` is the disoriented smoothing of the crossing `x` of the diagram `D`, taken locally in
the closed disc `K`, with the seams `m` and the fringe bits `f`.

The disc `K` is a closed disc with `x` in its interior and no other crossing; `D` meets its rim in
four points, and `D ∩ K` without `x` has four components, the legs.  With `(i, p)` the over branch
and `(j, q)` the under branch at `x`, the diagram inside `K` is two simple arcs, one of each branch,
that cross at `x` and end on the rim; nothing else of `D` lies in `K`.  The picture consists of two
disjoint arcs: the arc `γ 1` joins the points where the two outgoing legs leave `K`, and the arc
`γ (-1)` joins the points where the two incoming legs leave `K`.  Each arc is an injective path from
the end of the over leg to the end of the under leg, and `C ∩ K` is the union of the two arcs.

Each arc carries one seam: `m e` is a point of the arc `γ e` other than its two ends.  Every such
point is allowed, and different positions are different data.  The bit `f e` records the side of
the fringe of the seam `m e`: it is `true` when the fringe points along the arc toward the over
leg.  The bits are fixed by the sign `ε` of the crossing: `f e` is `true` exactly when `e * ε = 1`.
With both branches pointing upward, this is the fringe that faces right on both arcs.

The orientations of the halves of the arcs are not recorded: each half is directed as the leg that
it meets.  Among the two resolutions of the crossing (`Khovanov.PlaneDiagram.IsSmoothingAt`) this
picture is the one that is not the oriented smoothing: the resolution with the bit `true` at a
positive crossing and with the bit `false` at a negative crossing.

See more: standard textbooks
Convention: the local form, in a closed disc of a closed oriented link diagram; a seam is any interior point of its arc; its bit is true when the fringe points along the arc toward the over leg. -/
def PlaneDiagram.IsDisorientedSmoothingAt (D : PlaneDiagram) (x : ℝ × ℝ) (K C : Set (ℝ × ℝ))
    (m : SignType → ℝ × ℝ) (f : SignType → Bool) : Prop :=
  CurveDiagram.IsClosedDisc (ℝ × ℝ) K ∧
  x ∈ interior K ∧
  D.crossings ∩ K = {x} ∧
  (D.image ∩ frontier K).ncard = 4 ∧
  CurveDiagram.ncomp ((D.image ∩ K) \ {x}) = 4 ∧
  ∃ i u j v, D.IsCrossing x i u j v ∧
    ∃ (over under : SignType → ℝ × ℝ) (α : ∀ e, Path (over e) (under e)),
      (∀ e ∈ ({1, -1} : Set SignType),
        D.LegExit K i u e (over e) ∧
        D.LegExit K j v e (under e) ∧
        Function.Injective (α e) ∧
        m e ∈ α e '' Set.Ioo 0 1 ∧
        f e = decide (e * D.crossingSign i u j v = 1)) ∧
      Disjoint (Set.range (α 1)) (Set.range (α (-1))) ∧
      C ∩ K = Set.range (α 1) ∪ Set.range (α (-1)) ∧
      ∃ a₁ b₁ a₂ b₂ : ℝ, u ∈ Set.Ioo a₁ b₁ ∧ v ∈ Set.Ioo a₂ b₂ ∧
        D.image ∩ K = (fun t => (D.toFun i t).1) '' Set.Icc a₁ b₁ ∪
          (fun t => (D.toFun j t).1) '' Set.Icc a₂ b₂ ∧
        Set.InjOn (fun t => (D.toFun i t).1) (Set.Icc a₁ b₁) ∧
        Set.InjOn (fun t => (D.toFun j t).1) (Set.Icc a₂ b₂) ∧
        (∀ t ∈ Set.Ioo a₁ b₁, (D.toFun i t).1 ∈ interior K) ∧
        (∀ t ∈ Set.Ioo a₂ b₂, (D.toFun j t).1 ∈ interior K) ∧
        (fun t => (D.toFun i t).1) '' Set.Icc a₁ b₁ ∩
          (fun t => (D.toFun j t).1) '' Set.Icc a₂ b₂ = {x} ∧
        D.image ∩ frontier K =
          {(D.toFun i a₁).1, (D.toFun i b₁).1, (D.toFun j a₂).1, (D.toFun j b₂).1}

end Khovanov
