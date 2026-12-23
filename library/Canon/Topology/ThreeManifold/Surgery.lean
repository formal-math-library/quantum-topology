import Canon.Topology.ThreeManifold.ReshetikhinTuraev.Basic


open Set Topology unitInterval
open scoped Manifold

noncomputable section

namespace FramedLink

variable (L : FramedLink (ℝ × ℝ × ℝ))

def tubularNbhd : FramedLink (ℝ × ℝ × ℝ) where
  ι := L.ι
  toFun k := (L.toFun k).comp ⟨fun x => (x.1, band x.2.1, band x.2.2),
    continuous_fst.prodMk ((Continuous.subtype_mk (by fun_prop) _).prodMk
      (Continuous.subtype_mk (by fun_prop) _))⟩
  injective p q h := by
    have hb : Function.Injective band := fun s s' e => Subtype.ext (by
      have := congrArg Subtype.val e
      simp only [band] at this
      linarith)
    obtain ⟨h1, h2⟩ := Prod.mk.inj (@L.injective (p.1, (p.2.1, band p.2.2.1, band p.2.2.2))
      (q.1, (q.2.1, band q.2.2.1, band q.2.2.2)) h)
    simp only [Prod.mk.injEq] at h2
    exact Prod.ext h1 (Prod.ext h2.1 (Prod.ext (hb h2.2.1) (hb h2.2.2)))

/-- The pieces of the trace of surgery on the framed link `L`, before they are glued: the
4-ball, in the form of the closed half-space `ℝ³ × (-∞, 0]`, and one 2-handle `D² × I × I` for
each component of `L`. The half-space is the closed ball less one point of its boundary sphere,
and the plane `ℝ³ × {0}` bounding it is the 3-sphere less that point, the space in which `L` is
drawn.

Convention: the 4-ball less one boundary point is the closed half-space `ℝ³ × (-∞, 0]`, and `S³` less that point is its plane `ℝ³ × {0}`, holding the link; the point is added after the gluing, in `FramedLink.Trace`. The 2-handle `D² × D²` is `D² × I × I`, `D²` the closed unit disc of `ℂ`, `I` the unit interval. -/
abbrev TracePieces : Type :=
  ((ℝ × ℝ × ℝ) × Iic (0 : ℝ)) ⊕ Σ _ : L.ι, Metric.closedBall (0 : ℂ) 1 × I × I

def TraceGlue (a b : L.TracePieces) : Prop :=
  ∃ (k : L.ι) (ζ : Circle) (q : I × I),
    a = .inr ⟨k, ⟨ζ, mem_closedBall_zero_iff.2 (Circle.norm_coe ζ).le⟩, q⟩ ∧
      b = .inl (L.tubularNbhd.toFun k (ζ, q), ⟨0, self_mem_Iic⟩)

/-- The trace of surgery `W_L` on the framed link `L`, as a topological space: the pieces
`FramedLink.TracePieces`, each handle glued along `S¹ × I × I` onto the inner tube of its
component by `FramedLink.TraceGlue`, and the point at infinity, which closes the half-space up
to the 4-ball. The space is compact, Hausdorff and connected.

Convention: the space of `W_L`: the 4-ball is the half-space `ℝ³ × (-∞, 0]` with its point at infinity, added here, so `S³ = ℝ³ ∪ {∞}`. The orientation of `W_L` is the one extending that of the half-space for which the plane `ℝ³ × {0}`, as its boundary with the outward normal first, has the standard orientation of `ℝ³`: with `(x, y, z, t)` a point of `ℝ³ × ℝ`, the coordinates `(t, x, y, z)` are positive. `W_L` is connected, so there is one such orientation only. -/
abbrev Trace : Type := OnePoint (Quot L.TraceGlue)

def toTrace (x : ℝ × ℝ × ℝ) : L.Trace :=
  OnePoint.some (Quot.mk _ (.inl (x, ⟨0, self_mem_Iic⟩)))

end FramedLink
