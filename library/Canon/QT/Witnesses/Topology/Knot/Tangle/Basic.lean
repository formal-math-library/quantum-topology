import Canon.Topology.Knot.Tangle.Basic

namespace QT.Witnesses.Topology.Knot.Tangle.Basic

/-- The skeleton of the bead on a wire `A^z_x`: one circle (the bead `x`) and one arc (the wire
`z`) from the bottom point to the top point.
See more: Bar-Natan–Le–Thurston, Two applications of elementary knot theory to Lie algebras
and Vassiliev invariants, §4.2, Figure 1(a). -/
def beadSkeleton : TangleSkeleton := TangleSkeleton.beadOnWire

/-- The bead on a wire `A^z_x` as an (unframed) tangle: the wire `s ↦ (1, 0, s)` and the bead,
the circle of radius `1 / 2` around it in the plane `z = 1 / 2`, in the box of width `2` and
height `1`.
See more: Bar-Natan–Le–Thurston, Two applications of elementary knot theory to Lie algebras
and Vassiliev invariants, §4.2, Figure 1(a). -/
noncomputable def beadTangle : Tangle TangleSkeleton.beadOnWire :=
  FramedTangle.beadOnWire.toTangle

/-- The framed bead on a wire `A^z_x`: the bead with the zero framing `(0, 0, 1)`, the wire
framed by `(0, 1, 0)`.
See more: Bar-Natan–Le–Thurston, Two applications of elementary knot theory to Lie algebras
and Vassiliev invariants, §4.2, Figure 1(a). -/
noncomputable def beadFramed : FramedTangle TangleSkeleton.beadOnWire :=
  FramedTangle.beadOnWire

/-- The parenthesization `(• •)` of two points. -/
def parensTwo : Parenthesization 2 := ⟨some (.node () .nil .nil), rfl⟩

/-- The q-tangle `T_2` with `(• •)` at the top and at the bottom: the positive crossing of two
strands, the braiding `σ` of the category of q-tangles.
See more: Bar-Natan–Le–Thurston, Two applications of elementary knot theory to Lie algebras
and Vassiliev invariants, §3.1 (unnumbered) and proof of Theorem 1 (p. 14). -/
noncomputable def crossingQTangle : QTangle (TangleSkeleton.twist 2) where
  toFramedTangle := FramedTangle.twist 2
  topParens := parensTwo
  bottomParens := parensTwo

end QT.Witnesses.Topology.Knot.Tangle.Basic

