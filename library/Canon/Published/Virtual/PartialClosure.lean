/-
The partial closure of a virtual tangle diagram.
-/
import Canon.Published.Virtual.TangleDiagram

/-!
# The partial closure of a virtual tangle diagram

The last `m` outgoing ends of a tangle diagram are joined to its last `m` incoming ends by arcs that
have no crossings. For `m = 1` and ends numbered from left to right, this closes the rightmost
strand.

* `Published.Virtual.TangleDiagram.partialClosure m T`: the partial closure.
-/

namespace Published.Virtual

open DirectedCircuitAlgebra

/-- The wiring diagram with one input that joins the last `m` outgoing ends of the input to its last
`m` incoming ends, the outgoing end `q + k` to the incoming end `p + k`. The other ends of the input
become the ends of the output, with the same numbers, and there are no circles. -/
def closingDiagram (p q m : ℕ) : WiringDiagram (fun _ : Fin 1 => (p + m, q + m)) (p, q) where
  arc :=
    { toFun := fun
        | .inl a => .inr ⟨0, Fin.castAdd m a⟩
        | .inr ⟨_, b⟩ => Fin.addCases (fun b => .inl b) (fun k => .inr ⟨0, Fin.natAdd p k⟩) b
      invFun := fun
        | .inl b => .inr ⟨0, Fin.castAdd m b⟩
        | .inr ⟨_, a⟩ => Fin.addCases (fun a => .inl a) (fun k => .inr ⟨0, Fin.natAdd q k⟩) a
      left_inv := by
        rintro (a | ⟨i, b⟩)
        · simp
        · obtain rfl := Subsingleton.elim i 0
          induction b using Fin.addCases <;> simp
      right_inv := by
        rintro (b | ⟨i, a⟩)
        · simp
        · obtain rfl := Subsingleton.elim i 0
          induction a using Fin.addCases <;> simp }
  circles := 0

/-- The partial closure of a virtual tangle diagram: its last `m` outgoing ends are joined to its
last `m` incoming ends, in this order, without adding any crossings, and the other ends remain. For
a braid with the ends numbered from left to right this is the closure of the last `m` strands.

See more: goodman-hauschild-affine-bmw p.12
Original citation: Turaev, Quantum invariants of knots and 3-manifolds.
See more: standard notion (Goodman, Hauschild, Affine Birman–Wenzl–Murakami algebras and tangles in the solid
torus, arXiv:math/0411155, §2, definition of cl_n (p. 12); Aharonov, Jones, Landau, A Polynomial
Quantum Algorithm for Approximating the Jones Polynomial, arXiv:quant-ph/0511096, Definition 2.6)
Convention: the diagrams are those of directed virtual tangles, and `m` strands are closed at once; the source closes one strand, the rightmost one, of a tangle diagram. -/
noncomputable def TangleDiagram.partialClosure {p q : ℕ} (m : ℕ)
    (T : TangleDiagram (p + m) (q + m)) : TangleDiagram p q :=
  (Free Crossing).act (closingDiagram p q m) fun _ => T

end Published.Virtual
