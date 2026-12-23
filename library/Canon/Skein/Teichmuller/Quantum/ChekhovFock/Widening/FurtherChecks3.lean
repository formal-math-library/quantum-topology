import Canon.Skein.Teichmuller.Quantum.ChekhovFock

noncomputable section

namespace ChekhovFockFurtherChecks3

open CombinatorialTriangulation unitInterval

variable {Δ : CombinatorialTriangulation} {X : Type*} [TopologicalSpace X]

/-- Module `Canon.Skein.Teichmuller.Quantum.ChekhovFock`: the reverse gluing of `Vertex` agrees
with that of an ideal realization `T`. For sides `(f, i) ≠ (g, j)` carrying one edge, `T` glues
the point `triangleEdge i t` of `f` to the point `triangleEdge j (σ t)` of `g`; at `t = 0` the
formulas give the removed vertices `v_i`, `v_{j+1}` (no `x`, `y` exist there), and
`Δ.vertex (f, i) = Δ.vertex (g, j + 1)`.
Catalogue: qt-def-central-element-h-v-associated-to-a-vertex-of-the-triangulat. -/
theorem realization_glue_vertex (T : Δ.IdealRealization X) {f g : Δ.Face} {i j : Fin 3}
    (hne : (f, i) ≠ (g, j)) (hs : Δ.side f i = Δ.side g j) (t : I)
    (x y : Σ _ : Δ.Face, {x : stdSimplex ℝ (Fin 3) // ∀ k, x.1 k ≠ 1})
    (hx : x.1 = f ∧ x.2.1 = triangleEdge i t) (hy : y.1 = g ∧ y.2.1 = triangleEdge j (σ t)) :
    T.toFun x = T.toFun y ∧
      ((triangleEdge i 0 : stdSimplex ℝ (Fin 3)) : Fin 3 → ℝ) = Pi.single i 1 ∧
      ((triangleEdge j (σ 0) : stdSimplex ℝ (Fin 3)) : Fin 3 → ℝ) = Pi.single (j + 1) 1 ∧
      Δ.vertex (f, i) = Δ.vertex (g, j + 1) := by
  refine ⟨(T.apply_eq_iff x y).2
      (Relation.EqvGen.rel _ _ ⟨f, g, i, j, t, hne, hs, hx.1, hx.2, hy.1, hy.2⟩), ?_, ?_,
    Quot.sound ⟨f, g, i, j, hne, hs, rfl, rfl⟩⟩
  · simp [triangleEdge]
  · simp [triangleEdge]

end ChekhovFockFurtherChecks3
