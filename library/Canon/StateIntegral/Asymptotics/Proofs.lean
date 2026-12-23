import Canon.StateIntegral.Asymptotics.Statements
import Canon.Bridge.Proofs.Hyperbolic.FigureEightSurgery
import Canon.Bridge.Proofs.Hyperbolic.Knot
import Canon.Lemmas.AndersenKashaev.VolumeLimit
import Canon.Lemmas.FurtherTheory.FigureEightPartition.Triangulation
import Canon.Lemmas.FurtherTheory.KnotTriangulations.HTriangulation
import Canon.Lemmas.StateIntegral.PhiMeromorphic

/-!
# Semiclassical asymptotics of state integrals: proof

The state integral of the figure-eight knot is evaluated by steepest descent on the horizontal
line through its saddle point, and the volume of the complement by its decomposition into two
regular ideal tetrahedra.  The renormalised partition function of the H-triangulation is the state
integral.

## Main results

* `StateIntegral.figureEight_volume_asymptotics_proved`
-/

open Filter Topology MeasureTheory QuantumTeichmuller
open scoped Manifold

namespace StateIntegral

/-- The function `b ↦ (b + b⁻¹) ^ (-2)` is a bijection from `(0, 1]` onto `(0, 1/4]`. -/
theorem bijOn_hbar :
    Set.BijOn (fun b : ℝ => ((b + b⁻¹) ^ 2)⁻¹) (Set.Ioc 0 1) (Set.Ioc 0 (1 / 4)) := by
  refine ⟨fun b hb => ⟨by have := hb.1; positivity, ?_⟩, fun a ha b hb h => ?_, fun y hy => ?_⟩
  · have h2 : 2 ≤ b + b⁻¹ := by
      have := hb.1
      field_simp
      nlinarith [sq_nonneg (b - 1)]
    rw [one_div]
    exact inv_anti₀ (by norm_num) (by nlinarith)
  · have ha0 := ha.1
    have hb0 := hb.1
    rw [inv_inj, pow_left_inj₀ (by positivity) (by positivity) two_ne_zero] at h
    field_simp at h
    have h' : (a - b) * (a * b - 1) = 0 := by linear_combination h
    rcases mul_eq_zero.1 h' with h1 | h1
    · linarith
    · nlinarith [ha.2, hb.2]
  · set Q : ℝ := (√y)⁻¹ with hQ
    have hs : 0 < √y := Real.sqrt_pos.2 hy.1
    have hsq : √y * √y = y := Real.mul_self_sqrt hy.1.le
    have hQ2 : 2 ≤ Q := by
      have : √y ≤ 1 / 2 := by nlinarith [hy.2]
      rw [hQ, le_inv_comm₀ (by norm_num) hs]
      linarith
    set r : ℝ := √(Q ^ 2 - 4) with hr
    have hr2 : r * r = Q ^ 2 - 4 := Real.mul_self_sqrt (by nlinarith)
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    have hlt : r < Q := by nlinarith
    refine ⟨(Q - r) / 2, ⟨by linarith, by nlinarith⟩, ?_⟩
    have hb0 : (Q - r) / 2 ≠ 0 := by linarith
    have e : (Q - r) / 2 + ((Q - r) / 2)⁻¹ = Q := by
      rw [inv_eq_of_mul_eq_one_right (a := (Q - r) / 2) (b := (Q + r) / 2) (by nlinarith)]
      ring
    show (((Q - r) / 2 + ((Q - r) / 2)⁻¹) ^ 2)⁻¹ = y
    rw [e, hQ, inv_pow, inv_inv, sq, hsq]

/-- Faddeev's quantum dilogarithm is unchanged by `b ↦ b⁻¹`. -/
theorem faddeevPhi_inv_parameter (b : ℝ) (z : ℂ) :
    Complex.faddeevPhi b⁻¹ z = Complex.faddeevPhi b z := by
  simp only [Complex.faddeevPhi, abs_inv, inv_inv, min_comm |b|⁻¹ |b|, add_comm |b|⁻¹ |b|,
    inv_pos, Complex.ofReal_inv, div_inv_eq_mul]
  simp only [← div_eq_inv_mul, mul_comm _ (((|b| : ℝ)) : ℂ),
    mul_comm (4 * Complex.sinh (_ / _)), mul_left_comm (Complex.sinh _) (4 : ℂ), ← mul_assoc]

/-- The volume of the complement of a figure-eight knot in the 3-sphere is `6 Λ(π/3)`. -/
theorem toReal_volume_complement_figureEight
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : K.IsotopicB Knot.figureEight.toSphere) :
    (Hyperbolic.volume ↥K.complement).toReal = Hyperbolic.figureEightVolume 0 := by
  obtain ⟨e⟩ := Hyperbolic.nonempty_compl_carrier_homeomorph_orbitSpace hK
  have hv : Canon.HasHyperbolicVolume ↥K.complement (2 * Canon.regularIdealTetrahedronVolume) :=
    Canon.UpperHalfSpace3.FigureEight.hasHyperbolicVolume_quotient.congr e.symm
  rw [Hyperbolic.toReal_volume_of_hasHyperbolicVolume Knot.Link.isOrientableManifold_complement hv,
    Hyperbolic.figureEightVolume_zero, Canon.regularIdealTetrahedronVolume, ← mul_assoc]
  norm_num
  rfl

/-- The volume asymptotics of the state integral of the figure-eight knot, with the properties
of `ℏ`, of the quantum dilogarithm and of the integral that go with it.

By steepest descent for `∫ Φ_b(x) / Φ_b(-x)` on the line `Im x = 1 / 3b` through the saddle, with
the semiclassical expansion of `Φ_b` (`AndersenKashaev.exists_faddeevPhi_semiclassical`) and
dominated convergence (`AndersenKashaev.tendsto_dilogRatioIntegral`); the hyperbolic volume of the
complement is that of two regular ideal tetrahedra. -/
theorem figureEight_volume_limit
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : K.IsotopicB Knot.figureEight.toSphere) :
    let hbar : ℝ → ℝ := fun b => ((b + b⁻¹) ^ 2)⁻¹
    let V : ℝ := (Hyperbolic.volume ↥K.complement).toReal
    Set.BijOn hbar (Set.Ioc 0 1) (Set.Ioc 0 (1 / 4)) ∧
    Tendsto (fun b => hbar b / b ^ 2) (𝓝[>] 0) (𝓝 1) ∧
    (∀ (b : ℝ) (z : ℂ), 0 < b → Complex.faddeevPhi b⁻¹ z = Complex.faddeevPhi b z) ∧
    (∀ b : ℝ, 0 < b → Meromorphic (Complex.faddeevPhi b)) ∧
    (∀ b ε ε' : ℝ, 0 < b → 0 < ε → ε < (b + b⁻¹) / 2 → 0 < ε' → ε' < (b + b⁻¹) / 2 →
      Integrable (dilogRatioIntegrand b ε) ∧
        dilogRatioIntegral b ε = dilogRatioIntegral b ε') ∧
    2.02988 < V ∧ V < 2.02989 ∧
    ∀ ε : ℝ, 0 < ε → ε < 1 →
      (∀ᶠ b in 𝓝[>] 0, dilogRatioIntegral b ε ≠ 0) ∧
      Tendsto (fun b => 2 * Real.pi * hbar b * Real.log ‖dilogRatioIntegral b ε‖)
        (𝓝[>] 0) (𝓝 (-V)) ∧
      Tendsto (fun b => 2 * Real.pi * b ^ 2 * Real.log ‖dilogRatioIntegral b ε‖)
        (𝓝[>] 0) (𝓝 (-V)) := by
  intro hbar V
  have hV : V = Hyperbolic.figureEightVolume 0 := toReal_volume_complement_figureEight hK
  have hratio : Tendsto (fun b => hbar b / b ^ 2) (𝓝[>] 0) (𝓝 1) := by
    have h : Tendsto (fun b : ℝ => ((b ^ 2 + 1) ^ 2)⁻¹) (𝓝[>] 0) (𝓝 1) := by
      refine (Continuous.inv₀ (by fun_prop : Continuous fun b : ℝ => (b ^ 2 + 1) ^ 2)
        fun b => by positivity).tendsto' (0 : ℝ) 1 (by simp) |>.mono_left nhdsWithin_le_nhds
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with b hb
    have : b ≠ 0 := ne_of_gt hb
    simp only [hbar]
    field_simp
  refine ⟨bijOn_hbar, hratio, fun b z _ => faddeevPhi_inv_parameter b z,
    fun _ hb z => meromorphicAt_faddeevPhi hb z,
    fun b ε ε' hb h1 h2 h3 h4 => ⟨integrable_dilogRatioIntegrand hb h1 h2, by
      rw [AndersenKashaev.dilogRatioIntegral_eq_saddle hb h1 h2,
        AndersenKashaev.dilogRatioIntegral_eq_saddle hb h3 h4]⟩,
    hV ▸ Hyperbolic.figureEightVolume_zero_bounds.1,
    hV ▸ Hyperbolic.figureEightVolume_zero_bounds.2,
    fun ε h0 h1 => ?_⟩
  have hε : ∀ b : ℝ, 0 < b → 0 < ε ∧ ε < (b + b⁻¹) / 2 := fun b hb => by
    refine ⟨h0, h1.trans_le ?_⟩
    field_simp
    nlinarith [sq_nonneg (b - 1)]
  have hlog := AndersenKashaev.tendsto_log_norm_dilogRatioIntegral (ε := fun _ => ε) hε
  rw [← hV] at hlog
  refine ⟨?_, ?_, hlog⟩
  · have hne : (√(1 / √3) : ℝ) ≠ 0 := by positivity
    filter_upwards [AndersenKashaev.tendsto_dilogRatioIntegral.eventually_ne
      (Complex.ofReal_ne_zero.2 hne), self_mem_nhdsWithin] with b hb hb0 hzero
    obtain ⟨e1, e2⟩ := hε b hb0
    rw [AndersenKashaev.dilogRatioIntegral_eq_saddle hb0 e1 e2] at hzero
    rw [hzero, zero_div] at hb
    exact hb rfl
  · have h := hratio.mul hlog
    rw [one_mul] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with b hb
    have : b ≠ 0 := ne_of_gt hb
    field_simp

open Classical in
/-- **Volume asymptotics of the state integral of the figure-eight knot** (Andersen and Kashaev,
the part on the figure-eight knot of the theorem on the two simplest hyperbolic knots).

Route: the source's own, its calculation for the H-triangulation followed by steepest descent.
What the published proof cites:
* the partition function of the H-triangulation:
  `FurtherTheory.FigureEight.IsHTriangulation.exists_partitionValue`;
* the semiclassical formula for the quantum dilogarithm:
  `AndersenKashaev.exists_faddeevPhi_semiclassical`;
* the method of steepest descent: `AndersenKashaev.tendsto_dilogRatioIntegral`;
* the volume of the complement: `StateIntegral.toReal_volume_complement_figureEight`.

Departures: the source reads off its diagram that the three tetrahedra triangulate the pair of the
sphere and the knot, which is proved by a chain of subdivisions from a triangulation along a closed
braid (`FurtherTheory.isOneVertexHTriangulation_figureEightHTriangulation`); the partition function
is computed for every shape, not only for those that balance the two outer tetrahedra; the ratio of
the two dilogarithms is integrated as it stands, without their inversion relation; the contour is
the horizontal line through the saddle point (`AndersenKashaev.dilogRatioIntegral_eq_saddle`), not
the one of constant phase. -/
theorem figureEight_volume_asymptotics_proved
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : K.IsotopicB Knot.figureEight.toSphere) :
    let hbar : ℝ → ℝ := fun b => ((b + b⁻¹) ^ 2)⁻¹
    let V : ℝ := (Hyperbolic.volume ↥K.complement).toReal
    Set.BijOn hbar (Set.Ioc 0 1) (Set.Ioc 0 (1 / 4)) ∧
    Tendsto (fun b => hbar b / b ^ 2) (𝓝[>] 0) (𝓝 1) ∧
    (∀ (b : ℝ) (z : ℂ), 0 < b → Complex.faddeevPhi b⁻¹ z = Complex.faddeevPhi b z) ∧
    (∀ b : ℝ, 0 < b → Meromorphic (Complex.faddeevPhi b)) ∧
    (∀ b ε ε' : ℝ, 0 < b → 0 < ε → ε < (b + b⁻¹) / 2 → 0 < ε' → ε' < (b + b⁻¹) / 2 →
      Integrable (dilogRatioIntegrand b ε) ∧
        dilogRatioIntegral b ε = dilogRatioIntegral b ε') ∧
    (let Y : OrderedTriangulation := FurtherTheory.figureEightHTriangulation
      let e : Y.Edge := Y.edge (0 : Fin 3) ⟨{2, 3}, rfl⟩
      Y.IsOneVertexHTriangulation (Manifold.sphereOrientation 3) K e ∧
      ∃ φ : MvPolynomial (Y.Tet × Fin 3) ℝ, φ.totalDegree ≤ 2 ∧
        ∀ b ε : ℝ, 0 < b → b ≤ 1 → 0 < ε → ε < (b + b⁻¹) / 2 →
          let L : Filter Y.Shape := comap OrderedTriangulation.Shape.weight
            (𝓝 (Function.update (fun _ : Y.Edge => 2 * Real.pi) e 0))
          L.NeBot ∧ ∃ Z : Y.Shape → ℂ, (∀ᶠ α in L, α.HasPartitionValue (b : ℂ) (Z α)) ∧
            Tendsto (fun α => Complex.faddeevPhiC (b : ℂ)
                  (((Real.pi - α.weight e : ℝ) : ℂ) /
                    (2 * Real.pi * Complex.I * Real.sqrt (hbar b))) * Z α *
                Complex.exp (-(Complex.I *
                  (MvPolynomial.eval (fun s => α.angle s.1 s.2) φ : ℝ)) / hbar b))
              L (𝓝 (Complex.exp (-(Real.pi * Complex.I) / 12) * dilogRatioIntegral b ε))) ∧
    2.02988 < V ∧ V < 2.02989 ∧
    ∀ ε : ℝ, 0 < ε → ε < 1 →
      (∀ᶠ b in 𝓝[>] 0, dilogRatioIntegral b ε ≠ 0) ∧
      Tendsto (fun b => 2 * Real.pi * hbar b * Real.log ‖dilogRatioIntegral b ε‖)
        (𝓝[>] 0) (𝓝 (-V)) ∧
      Tendsto (fun b => 2 * Real.pi * b ^ 2 * Real.log ‖dilogRatioIntegral b ε‖)
        (𝓝[>] 0) (𝓝 (-V)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := figureEight_volume_limit K hK
  have hY : FurtherTheory.FigureEight.IsHTriangulation FurtherTheory.figureEightHTriangulation
      (Equiv.refl (Fin 3)) :=
    ⟨rfl, rfl, rfl, fun k i => by fin_cases k <;> fin_cases i <;> rfl⟩
  obtain ⟨φ, hφ, hlim⟩ := hY.exists_partitionValue
  refine ⟨h1, h2, h3, h4, h5, ⟨FurtherTheory.isOneVertexHTriangulation_figureEightHTriangulation hK,
    φ, hφ, fun b ε hb _ hε hε' => ⟨hY.neBot_comap_weight, ?_⟩⟩, h6⟩
  obtain ⟨Z, hZ, hlimZ⟩ := hlim b ε hb hε hε'
  exact ⟨Z, .of_forall hZ, hlimZ⟩

end StateIntegral
