/-
Tests for the circle action on a Seifert manifold.
-/
import Canon.Lemmas.Links3.Seifert.PresentationAction
import Canon.Published3.Seifert.PresentationAction

/-!
# Tests for `Published3.SeifertPresentation.circleAction`

* The action is continuous (`continuous_smul`).
* On the circle bundle it is free, its orbits are the fibres, and `θ` takes the section `{t = 1}` to
  the section `{t = θ}` (`smul_bundle_eq_iff`, `orbit_bundle`, `smul_bundle_one`).
* A point of the core of the `i`-th solid torus is fixed by the `|β_i|`-th roots of unity only
  (`smul_core_eq_iff`); if `β_i = 0` it is a fixed point.
-/

namespace Published3.SeifertPresentation

open Set Topology Manifold3 Metric
open scoped Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {n : ℕ} {α β : Fin (n + 2) → ℤ}
  (P : SeifertPresentation o α β)

/-- Value. On the circle bundle only `θ = 1` has fixed points. -/
theorem smul_bundle_eq_iff (θ : Circle) (x : holedAnnulus n × Circle) :
    letI := P.circleAction
    θ • P.bundle x = P.bundle x ↔ θ = 1 := by
  refine (Eq.congr_left (P.circleAction_bundle θ x.1 x.2)).trans ?_
  refine P.bundle_injective.eq_iff.trans ⟨fun h => ?_, fun h => ?_⟩
  · exact mul_eq_right.1 (congrArg Prod.snd h)
  · rw [h, one_mul]

/-- Value. The element `θ` takes the section `{t = 1}` to the section `{t = θ}`. -/
theorem smul_bundle_one (θ : Circle) (z : holedAnnulus n) :
    letI := P.circleAction
    θ • P.bundle (z, 1) = P.bundle (z, θ) :=
  (P.circleAction_bundle θ z 1).trans (by rw [mul_one])

/-- Value. The orbits in the circle bundle are its fibres. -/
theorem orbit_bundle (x : holedAnnulus n × Circle) :
    letI := P.circleAction
    MulAction.orbit Circle (P.bundle x) = P.bundle '' {y | y.1 = x.1} := by
  ext y
  constructor
  · rintro ⟨θ, rfl⟩
    exact ⟨(x.1, θ * x.2), rfl, (P.circleAction_bundle θ x.1 x.2).symm⟩
  · rintro ⟨⟨z, t⟩, rfl, rfl⟩
    exact ⟨t * x.2⁻¹, (P.circleAction_bundle _ x.1 x.2).trans (by rw [inv_mul_cancel_right])⟩

/-- Value. A point of the core of the `i`-th solid torus is fixed by the roots of unity of order
`β_i` only, so its orbit has multiplicity `|β_i|`. -/
theorem smul_core_eq_iff (θ : Circle) (i : Fin (n + 2)) (w : Circle) :
    letI := P.circleAction
    θ • P.tube i (0, w) = P.tube i (0, w) ↔ θ ^ β i = 1 := by
  refine (Eq.congr_left (P.circleAction_tube θ i 0 w)).trans ?_
  rw [mul_zero]
  refine (P.tube_injective i).eq_iff.trans ⟨fun h => ?_, fun h => ?_⟩
  · have := mul_eq_right.1 (congrArg Prod.snd h)
    rwa [zpow_neg, inv_eq_one] at this
  · rw [zpow_neg, h, inv_one, one_mul]

/-- Property. The action is continuous. -/
theorem continuous_smul :
    letI := P.circleAction
    Continuous fun x : Circle × M => x.1 • x.2 := by
  let := P.circleAction
  obtain ⟨hj, hg, -, hcov, -⟩ := P.isDehnFillingGluing
  have hq := isQuotientMap_sumElim_sigma (IsClosedEmbedding.id.prodMap hj)
    (fun i => (IsClosedEmbedding.id (X := Circle)).prodMap (hg i)) (by
      rw [range_prodMap, range_id, iUnion_congr fun i => range_prodMap]
      simp only [range_id, ← prod_iUnion, ← prod_union, hcov, univ_prod_univ])
  refine hq.continuous_iff.2 (continuous_sum_dom.2 ⟨?_, continuous_sigma fun i => ?_⟩)
  · have h : (fun x : Circle × M => x.1 • x.2) ∘ Prod.map id P.bundle =
        fun x => P.bundle (x.2.1, x.1 * x.2.2) :=
      funext fun x => P.circleAction_bundle x.1 x.2.1 x.2.2
    exact h ▸ hj.continuous.comp (by fun_prop)
  · have h : (fun x : Circle × (closedBall (0 : ℂ) 1 × Circle) => x.1 • P.tube i x.2) =
        fun x => P.tube i (⟨(x.1 ^ P.b i : Circle),
          mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩ * x.2.1, x.1 ^ (-β i) * x.2.2) :=
      funext fun x => P.circleAction_tube x.1 i x.2.1 x.2.2
    have hc : Continuous ((↑) : Circle → ℂ) := by fun_prop
    have hz : ∀ k : ℤ, Continuous fun x : Circle × (closedBall (0 : ℂ) 1 × Circle) => x.1 ^ k :=
      fun k => continuous_fst.zpow k
    exact h ▸ (hg i).continuous.comp ((((hc.comp (hz _)).subtype_mk _).mul (by fun_prop)).prodMk
      ((hz _).mul (by fun_prop)))

end Published3.SeifertPresentation
