import Canon.Topology.Knot.Kontsevich.Combinatorial

/-!
# Tests for the cut point of a circle

On a circle with three end points the uppermost becomes the lowest, and three moves give the diagram
back.
-/

namespace ParenthesizedTangle

namespace CombinatorialValueSanity

open StrandChord

/-- The uppermost end point on a circle becomes the lowest, and the intervals stay. -/
theorem rotate_example :
    rotate (Diagram.ofRaw {s(((Sum.inr 0 : Fin 3 ⊕ Fin 1), 0), (.inl 0, 0)),
        s((.inr 0, 1), (.inl 1, 0)), s((.inr 0, 2), (.inl 2, 0))}) 0 =
      Diagram.ofRaw {s(((Sum.inr 0 : Fin 3 ⊕ Fin 1), 1), (.inl 0, 0)),
        s((.inr 0, 2), (.inl 1, 0)), s((.inr 0, 0), (.inl 2, 0))} := by decide

/-- After three moves a circle with three end points looks as before. -/
theorem rotate_three_times (D : Diagram (Fin 3 ⊕ Fin 1))
    (hD : D = Diagram.ofRaw {s(((Sum.inr 0 : Fin 3 ⊕ Fin 1), 0), (.inl 0, 0)),
      s((.inr 0, 1), (.inl 1, 0)), s((.inr 0, 2), (.inl 2, 0))}) :
    rotate (rotate (rotate D 0) 0) 0 = D ∧ rotate D 0 ≠ D := by
  subst hD
  decide

end CombinatorialValueSanity

end ParenthesizedTangle
