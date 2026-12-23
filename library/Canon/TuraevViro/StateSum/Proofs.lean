/-
Proof that the Turaev–Viro state sums can be written with quantum 6j-symbols.
-/
import Canon.TuraevViro.StateSum.Statements
import Canon.Lemmas.TuraevViro.StateSum

/-!
# Proof of the `6j`-symbol form of the Turaev–Viro state sums

The two state sums run over the same colourings, so it is enough to compare the weights of one
admissible colouring; this is `TuraevViro.GluedTetrahedra.kauffmanLinsWeight_eq`.
-/

namespace TuraevViro

open QuantumGroup

/-- The `6j`-symbol form of the two Turaev–Viro state sums, for every triangulation by glued
tetrahedra of any space.

Route: the source cites no result and only says that the proof is a direct calculation; here it is
carried out term by term, the identity of the weights of one admissible colouring being
`TuraevViro.GluedTetrahedra.kauffmanLinsWeight_eq`. At a primitive `4r`-th root of unity, or a
primitive `2r`-th root with `r` odd, the quantum integers `[1], …, [r - 1]` do not vanish
(`TuraevViro.qIntNeZero_of_isPrimitiveRoot_four_mul`,
`TuraevViro.qIntNeZero_of_isPrimitiveRoot_two_mul`), so for an admissible colouring `c` the
factorials `[c(e)]!`, `[s - c(e)]!` and `[s + 1]!` of a face with half sum `s` are invertible. Each
difference `Q_b - T_a` of a tetrahedron is `s - c(e)` for one of its four sides with half sum `s`
and an edge `e` of that side, so the tetrahedral coefficient is the `6j`-symbol times the products
of the `[s - c(e)]!` of the four sides, divided by the `[c(e)]!` of the six edges
(`TuraevViro.tet_eq`); the inverse of the trihedral coefficient of a face is its face symbol times
the `[c(e)]!` of its three edges, divided by the square of the product of its `[s - c(e)]!`
(`TuraevViro.inv_theta_eq`). Every face is a side twice
(`TuraevViro.GluedTetrahedra.prod_side_eq_sq`) and every edge of a tetrahedron lies on two of its
sides (`TuraevViro.GluedTetrahedra.prod_tetEdge_eq_prod_face`), so these factors cancel in the
product over the triangulation. Departure: the space need not be a manifold; the identity holds for
every triangulation by glued tetrahedra of any space, with any set of ideal vertices. -/
theorem turaevViro_eq_sum_sixJ_proved (r : ℕ) (hr : 3 ≤ r) (A : ℂˣ)
    (hA : IsPrimitiveRoot A (4 * r) ∨ Odd r ∧ IsPrimitiveRoot A (2 * r))
    {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M) :
    (T.turaevViro r A =
        ((((A ^ 2 : ℂˣ) : ℂ) - ((A ^ 2)⁻¹ : ℂˣ)) ^ 2 / (-2 * r)) ^ Nat.card T.Vertex *
          ∑ c ∈ T.admissibleColourings r,
            (∏ e : T.Edge, (-1) ^ c e * QuantumGroup.qInt (A ^ 2) (c e + 1)) *
              (∏ f : T.Face, T.faceWeight A c f) * ∏ t : T.Tet, T.tetWeight A c t) ∧
      (Odd r →
        T.turaevViroSO3 r A =
          ((((A ^ 2 : ℂˣ) : ℂ) - ((A ^ 2)⁻¹ : ℂˣ)) ^ 2 / (-r)) ^ Nat.card T.Vertex *
            ∑ c ∈ (T.admissibleColourings r).filter fun c => ∀ e, Even (c e),
              (∏ e : T.Edge, (-1) ^ c e * QuantumGroup.qInt (A ^ 2) (c e + 1)) *
                (∏ f : T.Face, T.faceWeight A c f) * ∏ t : T.Tet, T.tetWeight A c t) := by
  have hQ : QIntNeZero (A ^ 2) r := by
    rcases hA with hA | ⟨hodd, hA⟩
    · exact qIntNeZero_of_isPrimitiveRoot_four_mul hA
    · exact qIntNeZero_of_isPrimitiveRoot_two_mul hodd hA
  have key : ∀ c ∈ T.admissibleColourings r, T.kauffmanLinsWeight A c =
      (∏ e : T.Edge, (-1) ^ c e * QuantumGroup.qInt (A ^ 2) (c e + 1)) *
        (∏ f : T.Face, T.faceWeight A c f) * ∏ t : T.Tet, T.tetWeight A c t := by
    intro c hc
    rw [GluedTetrahedra.admissibleColourings] at hc
    exact T.kauffmanLinsWeight_eq hQ (Finset.mem_filter.mp hc).2
  refine ⟨?_, fun _ => ?_⟩
  · rw [GluedTetrahedra.turaevViro, Finset.sum_congr rfl key]
  · rw [GluedTetrahedra.turaevViroSO3,
      Finset.sum_congr rfl fun c hc => key c (Finset.mem_filter.mp hc).1]

end TuraevViro
