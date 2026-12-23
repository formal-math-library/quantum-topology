import Canon.Lemmas.QuantisationTheory.FiveTwoPartition.Triangulations

/-!
# Shapes of the two triangulations of `5₂`

The angles `π/4, π/2, π/4` on two tetrahedra and `π/2, π/4, π/4` on the third balance the ideal
triangulation of the complement of `5₂` fully.  The weights of the H-triangulation come arbitrarily
near to `0` on the edge of the knot and to `2π` on the others.

## Main results

* `FurtherTheory.FiveTwo.exists_isFullyBalanced`
* `FurtherTheory.FiveTwo.neBot_comap_weight`
-/

noncomputable section

open QuantumTeichmuller QuantisationTheory.FiveTwo Filter
open scoped Real Topology

namespace FurtherTheory.FiveTwo

variable {X : OrderedTriangulation} {s : ℤˣ}

/-- The ideal triangulation has fully balanced shapes, on which the linear form of the partition
functions takes all values near zero. -/
theorem exists_isFullyBalanced {τ : Fin 3 ≃ X.Tet} (h : IsIdealTriangulation X τ s) {u : ℝ}
    (hu : |u| < π / 4) : ∃ α : X.Shape, α.IsFullyBalanced ∧ idealForm τ α.angle = u := by
  obtain ⟨hu₁, hu₂⟩ := abs_lt.1 hu
  obtain ⟨E, hE⟩ := h.exists_edges
  let A : Fin 3 → Fin 3 → ℝ :=
    ![![π / 4, π / 2, π / 4], ![π / 2 - u, π / 4 + u, π / 4], ![π / 4, π / 2 + u, π / 4 - u]]
  let α : X.Shape :=
    { angle := fun t => A (τ.symm t)
      angle_pos := fun t j => by
        generalize τ.symm t = k
        fin_cases k <;> fin_cases j <;> simp [A] <;> linarith
      sum_angle := fun t => by
        generalize τ.symm t = k
        fin_cases k <;> simp [A, Fin.sum_univ_three] <;> ring }
  refine ⟨α, fun d => ⟨fun t i q hb => ?_, ?_⟩, by simp [idealForm, α, A]⟩
  · obtain ⟨k, rfl⟩ := τ.surjective t
    rw [h.partner_eq, Prod.mk.injEq, τ.injective.eq_iff] at hb
    exact absurd (Prod.ext hb.1 hb.2)
      ((by decide : ∀ (t : Fin 3) (i : Fin 4), idealPartner t i ≠ (t, i)) k i)
  · obtain ⟨c, rfl⟩ := E.surjective d
    rw [weight_eq_sum _ hE]
    fin_cases c <;>
      simp [α, A, Fin.sum_univ_succ, idealEdges, pairNumber] <;>
      ring

open Classical in
/-- The H-triangulation has shapes whose weights come arbitrarily near to `0` on the knot and to
`2π` on the other edges. -/
theorem neBot_comap_weight {τ : Fin 4 ≃ X.Tet} (h : IsHTriangulation X τ s) :
    (comap OrderedTriangulation.Shape.weight
      (𝓝 (Function.update (fun _ : X.Edge => 2 * π) (X.edge (τ 0) (tetEdge 5)) 0))).NeBot := by
  obtain ⟨E, hE⟩ := h.exists_edges
  let u : ℕ → ℝ := fun n => π / ((n : ℝ) + 2)
  have hu : ∀ n, 0 < u n ∧ u n < π := fun n => by
    refine ⟨by positivity, ?_⟩
    simp only [u]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos, (n.cast_nonneg : (0 : ℝ) ≤ n)]
  let A : ℕ → Fin 4 → Fin 3 → ℝ := fun n =>
    ![![u n, (π - u n) / 2, (π - u n) / 2], ![π / 4, π / 2, π / 4], ![π / 2, π / 4, π / 4],
      ![π / 4, π / 2, π / 4]]
  let α : ℕ → X.Shape := fun n =>
    { angle := fun t => A n (τ.symm t)
      angle_pos := fun t j => by
        generalize τ.symm t = k
        fin_cases k <;> fin_cases j <;> simp [A] <;> linarith [hu n, Real.pi_pos]
      sum_angle := fun t => by
        generalize τ.symm t = k
        fin_cases k <;> simp [A, Fin.sum_univ_three] <;> ring }
  refine ((Filter.tendsto_comap_iff (f := α) (a := atTop)).2 ?_).neBot
  have hu0 : Tendsto u atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
  refine tendsto_pi_nhds.2 fun d => ?_
  obtain ⟨c, rfl⟩ := E.surjective d
  have hk : X.edge (τ 0) (tetEdge 5) = E 0 := hE 0 5
  rw [hk, Function.update_apply]
  simp only [Function.comp_def, weight_eq_sum _ hE, E.injective.eq_iff]
  have hp := (tendsto_const_nhds (x := 2 * π)).add hu0
  have hm := (tendsto_const_nhds (x := 2 * π)).sub hu0
  rw [add_zero] at hp
  rw [sub_zero] at hm
  fin_cases c <;> simp [α, A, Fin.sum_univ_succ, hEdges, pairNumber]
  exacts [hu0, hp.congr fun n => by ring, hm.congr fun n => by ring, hm.congr fun n => by ring,
    by ring]

end FurtherTheory.FiveTwo

end
