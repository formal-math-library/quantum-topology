import Canon.AlgebraicTopology.InstantonFloer.Singular.UnlinkFrobenius

open Set Topology InstantonFloer
open scoped Manifold ContDiff

namespace QT.Witnesses.AlgebraicTopology.InstantonFloer.Singular.UnlinkFrobenius

/-- The left end `1` or `1/2` of a chart window `(a, a + 1)` of the unit circle `ℝ/ℤ`. -/
noncomputable def window (b : Bool) : ℝ := if b then 1 / 2 else 1

/-- Chart windows start at `1/2` or later. -/
theorem half_le_window (b : Bool) : 1 / 2 ≤ window b := by
  cases b <;> norm_num [window]

/-- The flat 3-torus `ℝ³/ℤ³`. -/
abbrev FlatThreeTorus : Type := Fin 3 → UnitAddCircle

/-- The chart of the flat 3-torus on the window `∏ᵢ (aᵢ, aᵢ + 1)`: the inverse of the quotient
map `ℝ³ → ℝ³/ℤ³` there. -/
noncomputable def torusChart (c : Fin 3 → Bool) :
    OpenPartialHomeomorph FlatThreeTorus (EuclideanSpace ℝ (Fin 3)) :=
  (OpenPartialHomeomorph.pi fun i =>
    (AddCircle.openPartialHomeomorphCoe (1 : ℝ) (window (c i))).symm).trans
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.toHomeomorph.toOpenPartialHomeomorph

/-- The window used at a point of the circle: it avoids the point. -/
noncomputable def pick (t : UnitAddCircle) : Bool := by
  classical exact decide (t = ((1 : ℝ) : UnitAddCircle))

/-- A point of the circle avoids the end of its chosen window. -/
theorem ne_window_pick (t : UnitAddCircle) : t ≠ ((window (pick t) : ℝ) : UnitAddCircle) := by
  classical
  by_cases h : t = ((1 : ℝ) : UnitAddCircle)
  · have hp : pick t = true := by simp [pick, h]
    rw [hp, h, window, if_pos rfl]
    intro h'
    have := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 1 / 2)
      (x := 1) (y := 1 / 2) (by norm_num) (by norm_num)).1 h'
    norm_num at this
  · have hp : pick t = false := by simp [pick, h]
    rw [hp, window, if_neg Bool.false_ne_true]
    exact h

/-- The source of a chart of the flat 3-torus. -/
theorem mem_torusChart_source {c : Fin 3 → Bool} {q : FlatThreeTorus}
    (h : ∀ i, q i ≠ ((window (c i) : ℝ) : UnitAddCircle)) : q ∈ (torusChart c).source := by
  simp only [torusChart, OpenPartialHomeomorph.trans_source]
  refine ⟨fun i _ => h i, trivial⟩

/-- The flat 3-torus charted on `ℝ³`. -/
noncomputable instance : ChartedSpace (EuclideanSpace ℝ (Fin 3)) FlatThreeTorus where
  atlas := range torusChart
  chartAt q := torusChart fun i => pick (q i)
  mem_chart_source q := mem_torusChart_source fun i => ne_window_pick (q i)
  chart_mem_atlas _ := ⟨_, rfl⟩

/-- The changes of chart of the flat 3-torus are locally translations. -/
theorem transition_eventuallyEq (c d : Fin 3 → Bool) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ ((torusChart c).symm ≫ₕ torusChart d).source) :
    ∃ v, ((torusChart c).symm ≫ₕ torusChart d) =ᶠ[𝓝 x] fun y => y + v := by
  obtain ⟨-, hxs⟩ := hx
  have h : ∀ k, ((x k : ℝ) : UnitAddCircle) ≠ ((window (d k) : ℝ) : UnitAddCircle) :=
    fun k => hxs.1 k trivial
  have e : ∀ k, ∀ᶠ y in 𝓝 x, toIcoDiv one_pos (window (d k)) (y k) =
      toIcoDiv one_pos (window (d k)) (x k) := fun k =>
    ((EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.tendsto x).eventually
      (eventuallyEq_toIcoDiv_nhds one_pos (window (d k))
        (AddCommGroup.not_modEq_iff_ne_mod_zmultiples.mpr (h k)))
  refine ⟨WithLp.toLp 2 fun k => -(toIcoDiv one_pos (window (d k)) (x k) : ℝ), ?_⟩
  filter_upwards [e 0, e 1, e 2] with y h0 h1 h2
  ext k
  change toIcoMod one_pos (window (d k)) (y k) = _
  rw [← self_sub_toIcoDiv_zsmul]
  fin_cases k <;> simp [h0, h1, h2, sub_eq_add_neg]

/-- The flat 3-torus is a smooth 3-manifold. -/
instance : IsManifold (𝓡 3) ∞ FlatThreeTorus :=
  isManifold_of_contDiffOn _ _ _ fun e e' he he' => by
    obtain ⟨c, rfl⟩ := he
    obtain ⟨d, rfl⟩ := he'
    intro x hx
    obtain ⟨v, hv⟩ := transition_eventuallyEq c d (x := x) (by simpa using hx.1)
    exact ((contDiff_id.add contDiff_const).contDiffAt.congr_of_eventuallyEq
      (by simpa using hv)).contDiffWithinAt

/-- The change of charts of the flat 3-torus has derivative the identity. -/
theorem tangentCoordChange_eq_id {x y z : FlatThreeTorus}
    (hx : z ∈ (chartAt (EuclideanSpace ℝ (Fin 3)) x).source)
    (hy : z ∈ (chartAt (EuclideanSpace ℝ (Fin 3)) y).source) :
    tangentCoordChange (𝓡 3) x y z = ContinuousLinearMap.id ℝ _ := by
  have hp : extChartAt (𝓡 3) x z ∈
      ((chartAt (EuclideanSpace ℝ (Fin 3)) x).symm ≫ₕ
        chartAt (EuclideanSpace ℝ (Fin 3)) y).source := by
    simp only [extChartAt_coe, Function.comp_apply, OpenPartialHomeomorph.trans_source,
      OpenPartialHomeomorph.symm_source, modelWithCornersSelf_coe, id]
    exact ⟨(chartAt _ x).map_source hx, by rw [mem_preimage, (chartAt _ x).left_inv hx]; exact hy⟩
  obtain ⟨v, hv⟩ := transition_eventuallyEq _ _ hp
  rw [tangentCoordChange_def]
  have hv' : (extChartAt (𝓡 3) y ∘ (extChartAt (𝓡 3) x).symm) =ᶠ[𝓝 (extChartAt (𝓡 3) x z)]
      fun w => w + v := by
    refine hv.trans (Filter.Eventually.of_forall fun w => ?_)
    simp
  rw [(𝓡 3).range_eq_univ, fderivWithin_univ]
  exact ((hasFDerivAt_id _).add_const v).congr_of_eventuallyEq hv' |>.fderiv

/-- The orientation of the flat 3-torus by its charts (all of sign `+1`: the changes of chart are
translations). -/
noncomputable def torusOrientation : HQFT.ManifoldOrientation (𝓡 3) FlatThreeTorus where
  sign _ := 1
  eventually_coherent x := by
    filter_upwards [chart_source_mem_nhds (EuclideanSpace ℝ (Fin 3)) x] with y hy
    rw [tangentCoordChange_eq_id hy (mem_chart_source _ y)]
    simp

/-- The flat 3-torus `ℝ³/ℤ³` as a closed connected oriented smooth 3-manifold. -/
noncomputable def flatThreeTorus : OrientedThreeManifold where
  Y := FlatThreeTorus
  orientation := torusOrientation

/-- The `I^♮`-orientation data with `Λ c = ℤˣ` for every morphism `c` of `link*`: the two
orientations `±1`, composed by multiplication, the canonical orientation of a cylinder `1`. -/
def natOrientationData : INatOrientationData where
  Λ _ := ℤˣ
  ne_neg _ o := units_ne_neg_self o
  eq_or_eq_neg _ o o' := by
    rcases Int.units_eq_one_or o with rfl | rfl <;> rcases Int.units_eq_one_or o' with rfl | rfl <;>
      simp
  card_eq_two _ := by rw [Nat.card_eq_fintype_card, Fintype.card_units_int]
  compose _ o₁ o₂ := (o₁ * o₂ : ℤˣ)
  unit _ _ := (1 : ℤˣ)
  compose_neg_left _ o₁ o₂ := neg_mul (o₁ : ℤˣ) o₂
  compose_neg_right _ o₁ o₂ := mul_neg (o₁ : ℤˣ) o₂
  compose_assoc _ _ _ _ o₁ o₂ o₃ := mul_assoc (o₁ : ℤˣ) o₂ o₃
  compose_unit _ _ _ _ := mul_one (1 : ℤˣ)

/-- The two orientations of a morphism are distinct: `natOrientationData` is not degenerate. -/
theorem natOrientationData_card {X₁ X₀ : OrientedBasedLink} (c : BasedLinkCobordism X₁.1 X₀.1) :
    Nat.card (natOrientationData.Λ c) = 2 :=
  natOrientationData.card_eq_two c

/-- The squared norm of a vector of `ℝ⁴` in coordinates. -/
theorem norm_sq_eq (x : EuclideanSpace ℝ (Fin 4)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_four]
  simp only [Real.norm_eq_abs, sq_abs]

/-- The torus handle of the standard model lies in the open unit ball: a point of the upper
half-torus `(x₀² + x₁² + x₂² + 3/16)² = x₀² + x₂²` has norm `< 1`. -/
theorem norm_lt_one_of_torus {x : EuclideanSpace ℝ (Fin 4)} (h3 : x 3 = 0)
    (h : (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + 3 / 16) ^ 2 = x 0 ^ 2 + x 2 ^ 2) : ‖x‖ < 1 := by
  have hn := norm_sq_eq x
  rw [h3] at hn
  by_contra hc
  have h1 : 1 ≤ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by nlinarith [not_lt.1 hc]
  nlinarith [sq_nonneg (x 1)]

/-- On the unit sphere the standard model is the equator of the flat disc `x₂ = x₃ = 0`: this is
where it is glued to the product surface `K × [0, 1]` outside the ball. -/
theorem mem_standardTorusPiece_of_norm_eq_one_iff {x : EuclideanSpace ℝ (Fin 4)} (hx : ‖x‖ = 1) :
    x ∈ standardTorusPiece ↔ x 2 = 0 ∧ x 3 = 0 := by
  have hn := norm_sq_eq x
  rw [hx] at hn
  constructor
  · rintro ⟨-, h3, ⟨h2, -⟩ | ⟨-, h⟩⟩
    · exact ⟨h2, h3⟩
    · exact absurd hx (norm_lt_one_of_torus h3 h).ne
  · rintro ⟨h2, h3⟩
    refine ⟨mem_closedBall_zero_iff.2 hx.le, h3, Or.inl ⟨h2, ?_⟩⟩
    rw [h2, h3] at hn
    have hx0 : |x 0| ≤ 1 := abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (x 1)]) zero_le_one |>.2
      |> fun h => abs_le.2 ⟨(abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (x 1)])
        zero_le_one).1, h⟩
    nlinarith [sq_abs (x 0), abs_nonneg (x 0)]

/-- The arc `x × [0, 1]` of the torus-stabilised cylinder, in the standard chart the segment
`{(0, s, 0, 0) : |s| ≤ 1}` of the `x₁`-axis, lies in the flat part of the model (it misses the
two removed discs and the handle). -/
theorem arc_mem_standardTorusPiece {s : ℝ} (hs : |s| ≤ 1) :
    (!₂[0, s, 0, 0] : EuclideanSpace ℝ (Fin 4)) ∈ standardTorusPiece := by
  refine ⟨?_, ?_, Or.inl ⟨?_, ?_⟩⟩
  · rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), norm_sq_eq]
    simp only [Fin.isValue, Matrix.cons_val]
    nlinarith [sq_abs s, abs_nonneg s]
  all_goals simp only [Fin.isValue, Matrix.cons_val]
  nlinarith [sq_nonneg s]

end QT.Witnesses.AlgebraicTopology.InstantonFloer.Singular.UnlinkFrobenius
