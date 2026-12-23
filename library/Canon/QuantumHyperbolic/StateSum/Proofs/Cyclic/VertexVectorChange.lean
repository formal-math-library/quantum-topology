/-
A change of the vector at a vertex of a decorated complex.
-/
import Canon.QuantumHyperbolic.StateSum.Proofs.Cyclic.EdgeCount
import Canon.QuantumHyperbolic.StateSum.Proofs.Cyclic.VertexVectorSteps
import Canon.RelativeModular.Spherical.StateSum.Proofs.Gauge.SweepInduction
import Canon.RelativeModular.Spherical.StateSum.Proofs.Gauge.Instance

/-!
# Changing the vector at a vertex

The charges of a decorated complex pass to the decoration with another vector at one vertex whose
link is a sphere: the star is swept from one edge of the link to the other, and in between the
vertex and its double carry the two vectors.

## Main results

* `SpineCalculus.TetComplex.Decoration.passes_setPoint`: on a complex.
* `SpineCalculus.passes_setPoint_toTetComplex`: on the complex of an H-triangulation.
-/

noncomputable section

open QuantumHyperbolic Finset
open scoped Classical

namespace SpineCalculus.TetComplex

open Dilogarithm

variable {K : TetComplex} {v : K.Vertex}
  {L : LinkSphere {t : K.Tet // ∃ i, K.vertex t i = v} {f : K.Face // K.IsFaceAt v f}
  {e : K.Edge // v ∈ K.ends e}}
  {eS eN : K.Edge}

/-- **A change of the vector at a vertex passes charges.** -/
theorem Decoration.passes_setPoint (hL : K.IsStarSphere v L)
    (hSv : v ∈ K.ends eS) (hNv : v ∈ K.ends eN) (hne : eS ≠ eN)
    (hlink : ∀ e, e ∈ K.link ∧ v ∈ K.ends e ↔ e = eS ∨ e = eN)
    {N : ℕ} [NeZero N] (hN : Odd N) (hK : ∀ z : K.Vertex, ∃ t a, K.vertex t a = z)
    {D : K.Decoration} {y : Fin 2 → ℂ} (hD : D.IsFull) (hD' : (D.setPoint v y).IsFull)
    (hy : det2 (D.point v) y ≠ 0) : D.Passes N (D.setPoint v y) := by
  have hD'' : ((D.setPoint v y).setPoint v (D.point v)).IsFull := by
    rwa [setPoint_setPoint, setPoint_self]
  have hy' : det2 ((D.setPoint v y).point v) (D.point v) ≠ 0 := by
    rwa [point_setPoint, det2_comm, neg_ne_zero]
  obtain ⟨t, i, s, hi, his, rfl, X, hX, hXY, hQ⟩ := hL.sweep_induction hSv hNv
    (Q := fun X hX => D.Passes N (D.split y hX eS))
    (fun t i s hi his he hX => by
      subst he
      exact (passes_split_singleton hN hK hi his ((hlink _).2 (.inl rfl)).1 hX hD hD' hy).1)
    (fun X t P h hS hX hX' hQ => hQ.trans (h.passes_split hN hK hX hX' hS hD hD' hy).1)
    (fun X X' Y t P h hS hXY hXY' hX hX' hY hY' hQ => hQ.trans <|
      ((D.passes_split_complement y hN hX hY' hXY hSv hNv hne hlink hD hD' hy).1.trans
        (h.passes_split hN hK hY hY' hS hD' hD'' hy').2).trans
        (D.passes_split_complement y hN hX' hY hXY' hSv hNv hne hlink hD hD' hy).2)
  exact hQ.trans <| (D.passes_split_complement y hN hX (isSplitSet_singleton hi) hXY hSv hNv hne
    hlink hD hD' hy).1.trans (passes_split_singleton hN hK hi his ((hlink _).2 (.inr rfl)).1
      (isSplitSet_singleton hi) hD' hD'' hy').2

end SpineCalculus.TetComplex

namespace SpineCalculus

open TuraevViro TetComplex
open scoped Manifold

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {L : Set M} {H : HTriangulation M L}
  {π : H.tri.Tet → Equiv.Perm (Fin 4)}

/-- On the complex of an H-triangulation a change of the vector at a vertex passes charges. -/
theorem passes_setPoint_toTetComplex (hπ : H.tri.IsPositiveNumbering o π) {N : ℕ} [NeZero N]
    (hN : Odd N) {v : (toTetComplex H hπ).Vertex} {D : (toTetComplex H hπ).Decoration}
    {y : Fin 2 → ℂ} (hD : D.IsFull) (hD' : (D.setPoint v y).IsFull)
    (hy : det2 (D.point v) y ≠ 0) : D.Passes N (D.setPoint v y) := by
  have hK := exists_vertex_toTetComplex hπ
  obtain ⟨L', hL⟩ := exists_isStarSphere_toTetComplex hπ v
  obtain ⟨eS, eN, hSv, hNv, hne, hlink⟩ := exists_two_linkEdges_toTetComplex hπ v
  exact Decoration.passes_setPoint hL hSv hNv hne hlink hN hK hD hD' hy

end SpineCalculus

end
