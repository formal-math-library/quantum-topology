import Canon.Skein.RogerYang.Link

/-!
# Framed arcs of a punctured surface

The generalized framed links of a punctured surface consist of framed knots and of framed arcs,
which run from one puncture to another or to the same one.

## Main definitions

* `Published2.RogerYang.IsFramedArc V a`: the strip `a` is a framed arc of the surface punctured at
  `V`. -/

namespace Published2.RogerYang

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]

/-- The strip `a` on `[0, 1] × [-1, 1]` is a *framed arc* of the surface `Sbar` punctured at the
points of `V`: by itself it is a generalized framed link. So it is embedded in `Sbar × ℝ`, it lies
over a puncture exactly at its two ends, and these are vertical segments that `a` runs through
upwards.

See more: roger-yang-skein-algebra-arcs p.5
Convention: strips are smooth up to their ends, and heights are arbitrary reals. -/
def IsFramedArc (V : Set Sbar) (a : ℝ × ℝ → Sbar × ℝ) : Prop :=
  Skein.RogerYang.IsLinkParam V (fun i : Fin 0 => i.elim0) fun _ : Fin 1 => a

end Published2.RogerYang
