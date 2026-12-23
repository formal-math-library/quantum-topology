/-
Tests for the charts at a Nahm pole.
-/
import Canon.Gauge.NahmPole.Sanity
import Canon.Published2.NahmPole.PoleChart

/-!
# Tests for the charts at a Nahm pole

The Nahm pole boundary condition asks for a pole chart around each boundary point.  The standard
chart of the half space is one for the model fields.  In a pole chart the one-form has the residue
`∑ tₐ eᵃ`, so that the size of the pole is fixed and regular fields have no pole chart that meets
the boundary.
-/

namespace Published2.NahmPole.PoleChartSanity

open Set Filter KapustinWitten KapustinWitten.HalfSpace KapustinWitten.NahmPoleSanity
open scoped Manifold ContDiff Bundle Matrix Topology

universe w

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}
  {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : W => TangentSpace (𝓡∂ 4) x)}
  {o : Manifold.Orientation (𝓡∂ 4) W} {t : Fin 3 → 𝔸} {F : Fields P} {ε : ℝ}
  {φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)}

/-- Property. **The Nahm pole boundary condition** of a triple that satisfies the relations of
`su(2)` asks for pole charts around all boundary points, with one exponent `ε > 0`, and `ε > 1/2`
if spin one half occurs in the Lie algebra. -/
theorem isNahmPole_iff :
    IsNahmPole g o t F ↔
      ((∀ a, t a ∈ Submodule.span ℝ (Gauge.lieAlgebra G)) ∧
        t 0 * t 1 - t 1 * t 0 = t 2 ∧ t 1 * t 2 - t 2 * t 1 = t 0 ∧ t 2 * t 0 - t 0 * t 2 = t 1) ∧
      ∃ ε : ℝ, 0 < ε ∧
        ((∃ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G), X ≠ 0 ∧
            ∑ a, (t a * (t a * X - X * t a) - (t a * X - X * t a) * t a) = -(3 / 4 : ℝ) • X) →
          1 / 2 < ε) ∧
        ∀ x ∈ (𝓡∂ 4).boundary W, ∃ φ, x ∈ φ.source ∧ IsPoleChart g o t F ε φ := by
  refine and_congr_right fun _ => exists_congr fun ε => and_congr_right fun _ =>
    and_congr_right fun _ => forall₂_congr fun x _ => exists_congr fun φ => ?_
  constructor
  · rintro ⟨i, u, v, e, C, ⟨hx, ho, hp, hs⟩, h⟩
    exact ⟨hx, ho, hp, i, u, v, e, C, hs, h⟩
  · rintro ⟨hx, ho, hp, i, u, v, e, C, hs, h⟩
    exact ⟨i, u, v, e, C, ⟨hx, ho, hp, hs⟩, h⟩

/-- Example. The standard chart of the flat half space is a pole chart for the model fields `A = 0`,
`Φ = ∑ tₐ dxᵃ / y`, with every exponent, as there is no remainder. -/
theorem isPoleChart_poleFields (ht : ∀ a, t a ∈ Submodule.span ℝ (Gauge.lieAlgebra G)) (ε : ℝ) :
    IsPoleChart metric HalfSpace.orientation t (poleFields t ht) ε chart := by
  have hA : (poleFields t ht).connectionIn chart PUnit.unit = 0 := connectionIn_poleFields _ _
  have hΦ : ∀ z : Coord, 0 < z 3 → ∀ μ, (poleFields t ht).higgsIn chart PUnit.unit z μ =
      (z 3)⁻¹ • (Fin.snoc t 0 : Fin 4 → 𝔸) μ := fun z hz μ => higgsIn_poleFields hz _ μ
  refine ⟨isOrientedChart_chart, isProductChart_chart, PUnit.unit, 1, 1, fun _ => 1, 0,
    subset_univ _,
    ⟨contDiffOn_const, contDiffOn_const, fun z _ => ⟨G.one_mem, G.one_mem, by simp, by simp⟩⟩,
    ⟨fun _ _ => contDiffOn_const, fun z hz => ⟨by simp, ?_⟩⟩, fun z _ hpos μ => ?_,
    fun ℓ _ z₀ _ _ => ⟨fun a => ?_, ?_⟩⟩
  · ext a b
    simp [gram_chart (mem_domain_chart.1 hz), Matrix.one_apply]
  · rw [hA, hΦ z hpos]
    refine ⟨by simp, le_of_eq ?_⟩
    rw [zero_mul, norm_eq_zero]
    induction μ using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last, Fin.snoc_last]
      simp
    | cast a => simp [Matrix.one_apply]
  · simpa [hA] using tendsto_const_nhds
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [hΦ z hz.2]
    simp [Fin.snoc]

omit [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W] in
/-- The normal line at a boundary point of a chart stays in the chart for a while. -/
theorem eventually_normal_line {z : Coord} (hz : z ∈ domain φ) (h3 : z 3 = 0) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), z + s • (Pi.single 3 1 : Coord) ∈ domain φ ∧
      (z + s • (Pi.single 3 1 : Coord)) 3 = s ∧ 0 < s := by
  obtain ⟨U, hU, hDU⟩ := exists_isOpen_domain_eq φ
  have hc : ContinuousAt (fun s : ℝ => z + s • (Pi.single 3 1 : Coord)) 0 := by fun_prop
  filter_upwards [nhdsWithin_le_nhds (hc.preimage_mem_nhds (hU.mem_nhds (by
    rw [zero_smul, add_zero]
    exact (hDU ▸ hz : z ∈ U ∩ _).1))), self_mem_nhdsWithin] with s hs (hpos : 0 < s)
  have h4 : (z + s • (Pi.single 3 1 : Coord)) 3 = s := by simp [h3]
  rw [hDU]
  exact ⟨⟨hs, h4.ge.trans' hpos.le⟩, h4, hpos⟩

/-- Property. **The residue.**  In a pole chart of positive exponent `y Φ` tends in the gauge to
`∑ tₐ eᵃ` at the boundary, along each normal line. -/
theorem exists_tendsto_residue (h : IsPoleChart g o t F ε φ) (hε : 0 < ε) :
    ∃ (i : P.ι) (u v : Coord → 𝔸) (e : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ),
      (∀ z ∈ domain φ, u z * v z = 1 ∧ v z * u z = 1 ∧ 0 < (e (Fin.init z)).det ∧
        (e (Fin.init z))ᵀ * e (Fin.init z) = (gram g φ z).submatrix Fin.castSucc Fin.castSucc) ∧
      ∀ z ∈ domain φ, z 3 = 0 → ∀ b : Fin 3,
        Tendsto (fun s : ℝ => s • (v (z + s • Pi.single 3 1) *
            F.higgsIn φ i (z + s • Pi.single 3 1) b.castSucc * u (z + s • Pi.single 3 1)))
          (𝓝[>] 0) (𝓝 (∑ a, e (Fin.init z) a b • t a)) := by
  obtain ⟨-, -, i, u, v, e, C, -, ⟨-, -, hu⟩, ⟨-, he⟩, hb, -⟩ := h
  refine ⟨i, u, v, e, fun z hz => ⟨(hu z hz).2.2.1, (hu z hz).2.2.2, he z hz⟩,
    fun z hz h3 b => tendsto_of_bound (C := C) hε ?_⟩
  filter_upwards [eventually_normal_line hz h3] with s ⟨h5, h4, hpos⟩
  have h6 := (hb _ h5 (h4.symm ▸ hpos) b.castSucc).2
  have h7 : Fin.init (z + s • (Pi.single 3 1 : Coord)) = Fin.init z := funext fun a => by
    simp [Fin.init, Pi.single_eq_of_ne (show a.castSucc ≠ (3 : Fin 4) from
      (Fin.castSucc_lt_last a).ne)]
  rwa [h4, Fin.snoc_castSucc, h7] at h6

/-- Non-example. A chart with a boundary point in which `Φ` vanishes is no pole chart of a non-zero
triple. -/
theorem not_isPoleChart_of_higgsIn_eq_zero
    (hF : ∀ i, ∀ z ∈ domain φ, 0 < z 3 → F.higgsIn φ i z = 0) (ht : t ≠ 0) (hε : 0 < ε)
    {z : Coord} (hz : z ∈ domain φ) (h3 : z 3 = 0) : ¬ IsPoleChart g o t F ε φ := by
  intro h
  obtain ⟨i, u, v, e, he, hlim⟩ := exists_tendsto_residue h hε
  have hw : ∀ b, ∑ a, e (Fin.init z) a b • t a = 0 := fun b =>
    tendsto_nhds_unique (hlim z hz h3 b) (tendsto_const_nhds.congr' (by
      filter_upwards [eventually_normal_line hz h3] with s ⟨h5, h4, hpos⟩
      rw [hF i _ h5 (h4.symm ▸ hpos), Pi.zero_apply, mul_zero, zero_mul, smul_zero]))
  have hu : IsUnit (e (Fin.init z)).det := isUnit_iff_ne_zero.2 (he z hz).2.2.1.ne'
  refine ht (funext fun a => ?_)
  have h1 : ∑ b, (e (Fin.init z))⁻¹ b a • ∑ c, e (Fin.init z) c b • t c = t a := by
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, mul_comm ((e (Fin.init z))⁻¹ _ a), ← Matrix.mul_apply,
      Matrix.mul_nonsing_inv _ hu, Matrix.one_apply]
    simp
  rw [← h1]
  simp [hw]

/-- Value. **The size of the pole.**  If the standard chart of the half space is a pole chart of
`t₁, t₂, t₃` for the fields `A = 0`, `Φ = ∑ sₐ dxᵃ / y` with real coefficients, then
`∑ sₐ² = ∑ tₐ²`. -/
theorem sum_sq_eq_of_isPoleChart {s t : Fin 3 → ℝ}
    (hs : ∀ a, s a ∈ Submodule.span ℝ (Gauge.lieAlgebra (⊤ : Submonoid ℝ))) (hε : 0 < ε)
    (h : IsPoleChart metric HalfSpace.orientation t (poleFields s hs) ε chart) :
    ∑ a, s a ^ 2 = ∑ a, t a ^ 2 := by
  obtain ⟨i, u, v, e, he, hlim⟩ := exists_tendsto_residue h hε
  have h0 : (0 : Coord) ∈ domain chart := mem_domain_chart.2 le_rfl
  have hres : s = t ᵥ* e (Fin.init (0 : Coord)) := funext fun b => by
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) ((hlim 0 h0 rfl b).trans_eq ?_)
    · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      have h3 : ((0 : Coord) + r • (Pi.single 3 1 : Coord)) 3 = r := by simp
      have h4 := (he (0 + r • Pi.single 3 1) (mem_domain_chart.2 (h3.symm ▸ hr.le))).2.1
      rw [higgsIn_poleFields (h3.symm ▸ hr) i, h3, Fin.snoc_castSucc, mul_right_comm, h4, one_mul,
        smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    · exact congrArg 𝓝 (Finset.sum_congr rfl fun a _ => mul_comm _ _)
  have h1 : (e (Fin.init (0 : Coord)))ᵀ * e (Fin.init (0 : Coord)) = 1 := by
    rw [(he 0 h0).2.2.2, gram_chart le_rfl]
    exact Matrix.submatrix_one _ (Fin.castSucc_injective 3)
  have h2 : s ⬝ᵥ s = t ⬝ᵥ t := by
    rw [hres, ← Matrix.dotProduct_mulVec, Matrix.mulVec_vecMul, mul_eq_one_comm.1 h1,
      Matrix.one_mulVec]
  simpa [dotProduct, sq] using h2

end Published2.NahmPole.PoleChartSanity
