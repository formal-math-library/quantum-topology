/-
Tests of the ghost vacua of a pointed curve and of their preferred frames.
-/
import Canon.TopologicalTheories.ConformalBlocks.FlatSections.GhostVacua
import Canon.TopologicalTheories.ConformalBlocks.FlatSections.GhostModes.Sanity
import Canon.TopologicalTheories.ConformalBlocks.Frame.Sanity
import Canon.TopologicalTheories.ConformalBlocks.MarkedCurve.Sanity
import Canon.Lemmas.FurtherNotions.Ghost.ChangeOfFrame
import Canon.Lemmas.FurtherNotions.Ghost.LowGenus

/-!
# Tests: ghost vacua

* The ghost vacua of every pointed curve form a line, of which each Lagrangian subgroup gives a
  frame, unique up to its sign.
* The frames of two Lagrangian subgroups differ by the determinant of the periods; on a torus those
  of the two circles differ by the ratio of its periods.
* In genus zero the preferred frame is the ghost vacuum with the value `1` at the zero mode of `c`
  at any of the points; on the Riemann sphere there is exactly one.
* On a torus with one point the value of the preferred frame of a circle is the inverse of the
  period on that circle.
* A ghost vacuum takes the same value at the zero modes of `c` at all points of a component, and
  vanishes at the vacuum vector, so that not every linear form is one.
* The connection form in a frame is unique, and changes by a logarithmic derivative with the frame.
-/

noncomputable section

open AlgebraicTopology BordismB FarTopology.ConformalBlocks
open FarTopology.ConformalBlocks.Connection (monomialAt residueSum_monomialAt)

namespace FurtherNotions.Ghost.Test

variable {S : MarkedSurface} {m : ℕ} {c : PointedCurve S m}
  {L L' : Submodule ℤ (singularCohomologyB ℤ S.surface.carrier ℤ 1)}
  {e e' : Module.Dual ℂ (Fock (PointIndex S m))}

/-- **The ghost vacua of every pointed curve form a line.** -/
theorem finrank_vacua_eq_one (c : PointedCurve S m) : Module.finrank ℂ (vacua c) = 1 :=
  finrank_vacua c

/-- **A Lagrangian subgroup gives a frame of this line**, unique up to its sign. -/
theorem exists_isPreferredFrame_forall (c : PointedCurve S m) (hL : S.surface.IsCupLagrangian L) :
    ∃ e, IsPreferredFrame c L e ∧ e ≠ 0 ∧ (∀ e' ∈ vacua c, ∃ a : ℂ, e' = a • e) ∧
      ∀ e', IsPreferredFrame c L e' → e' = e ∨ e' = -e := by
  obtain ⟨e, he⟩ := exists_isPreferredFrame c hL
  obtain ⟨v, hv⟩ := he.exists_apply_eq_one
  refine ⟨e, he, fun h => ?_, fun e' he' => he.exists_eq_smul hL he', fun e' he' =>
    he'.eq_or_eq_neg he hL⟩
  rw [h] at hv
  exact zero_ne_one hv

/-- Of the multiples of a preferred frame at most the negative is one again. -/
theorem not_isPreferredFrame_smul (hL : S.surface.IsCupLagrangian L) (he : IsPreferredFrame c L e)
    {a : ℂ} (ha : a ≠ 1) (ha' : a ≠ -1) : ¬ IsPreferredFrame c L (a • e) := fun h => by
  obtain ⟨v, hv⟩ := he.exists_apply_eq_one
  rcases h.eq_or_eq_neg he hL with h1 | h1 <;> have h2 := LinearMap.congr_fun h1 v
  · exact ha (by simpa [hv] using h2)
  · exact ha' (by simpa [hv] using h2)

/-- **The change of the Lagrangian subgroup**: the preferred frames of two subgroups differ by the
determinant of the matrix of periods, up to a sign. -/
theorem isPreferredFrame_eq_det_smul_or {n : ℕ} {R : Matrix (Fin n) (Fin n) ℂ}
    (hL : S.surface.IsCupLagrangian L) (hL' : S.surface.IsCupLagrangian L')
    (hR : letI := c.complexStructure.chartedSpace; IsPeriodRatio S.surface L L' R)
    (he : IsPreferredFrame c L e) (he' : IsPreferredFrame c L' e') :
    e = R.det • e' ∨ e = -R.det • e' :=
  he.eq_det_smul hR hL hL' he'

/-- **On one component the points are equivalent**: a ghost vacuum has the same value at the zero
mode of `c` at each of them. -/
theorem apply_cMode_vacuum_eq (he : e ∈ vacua c) {i j : PointIndex S m}
    (hij : c.point j ∈ connectedComponent (c.point i)) :
    e (cMode i 0 (vacuum _)) = e (cMode j 0 (vacuum _)) := by
  classical
  let := c.complexStructure.chartedSpace
  have : RiemannSurface S.surface.carrier := c.complexStructure.isRiemannSurface
  let P : CFT.InsertionData S.surface.carrier (PointIndex S m) := c.insertion
  obtain ⟨u, ⟨η, hη, hu⟩, r, hr, hur⟩ := Submodule.mem_sup.1 (monomialAt_sub_mem_formTuples_sup P
    c.complexStructure.hasRegularCharts c.complexStructure.contMDiffOn_chart hij)
  have h1 : formMode (monomialAt i (-1)) (vacuum (PointIndex S m)) -
      formMode (monomialAt j (-1)) (vacuum _) = formMode u (vacuum _) := by
    rw [← formModes_apply, ← formModes_apply, ← LinearMap.sub_apply, ← map_sub, ← hur, map_add,
      LinearMap.add_apply, formModes_apply, formModes_apply, formMode_vacuum hr, add_zero]
  rw [← sub_eq_zero, ← map_sub]
  simpa [formMode_monomialAt, he.2 η u hη hu] using congrArg e h1

/-- **Ghost vacua vanish at the vacuum vector**, on a surface which is not empty. -/
theorem apply_vacuum_eq_zero [Nonempty S.surface.carrier] (he : e ∈ vacua c) :
    e (vacuum _) = 0 := by
  classical
  let := c.complexStructure.chartedSpace
  have : RiemannSurface S.surface.carrier := c.complexStructure.isRiemannSurface
  obtain ⟨q, -⟩ := c.exists_point_mem (Classical.arbitrary _)
  have h := he.1 1 (CFT.InsertionData.one_mem_expansions c.insertion) (cMode q 0 (vacuum _))
  have h1 := LinearMap.congr_fun (functionMode_mul_formMode_add 1 (monomialAt q (-1))) (vacuum _)
  rw [formMode_monomialAt, neg_add_cancel, LinearMap.add_apply, Module.End.mul_apply,
    Module.End.mul_apply, functionMode_vacuum (f := 1) fun i k hk =>
      HahnSeries.coeff_single_of_ne hk.ne, map_zero, add_zero, residueSum_comm,
    residueSum_monomialAt, sub_neg_eq_add, neg_add_cancel] at h1
  rw [h1] at h
  simpa using h

/-- **In genus zero**, on a connected surface whose Lagrangian subgroup is zero, the preferred frame
is the ghost vacuum with the value `1` at the zero mode of `c` at a point. -/
theorem isPreferredFrame_bot_iff [ConnectedSpace S.surface.carrier]
    (hL : S.surface.IsCupLagrangian ⊥) (i : PointIndex S m) :
    IsPreferredFrame c ⊥ e ↔ e ∈ vacua c ∧ e (cMode i 0 (vacuum _)) = 1 := by
  have huniv : ∀ x y : S.surface.carrier, y ∈ connectedComponent x := fun x y => by
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    exact Set.mem_univ y
  have key : ∀ {e}, IsPreferredFrame c ⊥ e → e (cMode i 0 (vacuum _)) = 1 := by
    rintro e ⟨he, g, h, ω, w, q, ⟨-, a, γ, ha, hsa, -⟩, -, hq, hv⟩
    obtain rfl : g = 0 := by
      by_contra hg
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hg
      exact ha.ne_zero 0 ((Submodule.mem_bot ℤ).1 (hsa ▸ Submodule.subset_span ⟨0, rfl⟩))
    obtain ⟨k, -, hk⟩ := hq (c.point i)
    obtain rfl : h = 1 := by
      have : Unique (Fin h) := ⟨⟨k⟩, fun l => hk l (huniv _ _)⟩
      exact (Fintype.card_fin h).symm.trans Fintype.card_unique
    have h1 := (hv Fin.elim0).trans Matrix.det_isEmpty
    rw [apply_cMode_vacuum_eq he (huniv _ (c.point (q 0)))]
    simpa using h1
  refine ⟨fun h => ⟨h.1, key h⟩, fun ⟨he, h1⟩ => ?_⟩
  obtain ⟨e₀, he₀⟩ := exists_isPreferredFrame c hL
  obtain ⟨a, rfl⟩ := he₀.exists_eq_smul hL he
  rw [LinearMap.smul_apply, key he₀, smul_eq_mul, mul_one] at h1
  rwa [h1, one_smul]

/-- In genus zero there is exactly one preferred frame. -/
theorem existsUnique_isPreferredFrame_bot [ConnectedSpace S.surface.carrier] (c : PointedCurve S m)
    (hL : S.surface.IsCupLagrangian ⊥) : ∃! e, IsPreferredFrame c ⊥ e := by
  obtain ⟨i, -⟩ := c.exists_point_mem (Classical.arbitrary _)
  obtain ⟨e, he⟩ := exists_isPreferredFrame c hL
  refine ⟨e, he, fun e' he' => ?_⟩
  obtain ⟨a, rfl⟩ := he.exists_eq_smul hL he'.1
  have h := ((isPreferredFrame_bot_iff hL i).1 he').2
  rw [LinearMap.smul_apply, ((isPreferredFrame_bot_iff hL i).1 he).2, smul_eq_mul, mul_one] at h
  rw [h, one_smul]

section Examples

open FarTopology.PlumbedTorus FrameTests HahnSeries Manifold.FlatTorus

/-- **Example**: the Riemann sphere with one point and the coordinate `a (z - b)` there has exactly
one preferred frame. -/
theorem existsUnique_isPreferredFrame_sphere {a : ℂ} (ha : a ≠ 0) (b : ℂ) :
    ∃! e, IsPreferredFrame (MarkedCurveSanity.plainCurve ha b) ⊥ e := by
  have : ConnectedSpace MarkedCurveSanity.plainSphere.surface.carrier :=
    { toPreconnectedSpace := FarTopology.RoundSphere.preconnectedSpace_sphere
      toNonempty := ⟨MarkedSurface.sphereNorth⟩ }
  exact existsUnique_isPreferredFrame_bot _ (ClosedOrientedManifold.isIntegralLagrangian_sphere ⊥)

/-- **Example**: on a torus the preferred frames of the two circles differ by the ratio of the
periods, up to a sign. -/
theorem isPreferredFrame_torus
    (r : Manifold.FlatTorus 2 → Module.RaySpace (EuclideanSpace ℝ (Fin 2))) (k : ℤ)
    {e e' : Module.Dual ℂ (Fock (PointIndex (SphereTorus.markedTorusWith ∅ r) 1))}
    (he : IsPreferredFrame (torusCurve r k) (Submodule.span ℤ {windingClassTwo ℤ}) e)
    (he' : IsPreferredFrame (torusCurve r k) (Submodule.span ℤ {windingClassOne ℤ}) e') :
    e = torusRatio k • e' ∨ e = -torusRatio k • e' := by
  have hR : letI := (torusCurve r k).complexStructure.chartedSpace
      IsPeriodRatio (SphereTorus.markedTorusWith ∅ r).surface (Submodule.span ℤ {windingClassTwo ℤ})
        (Submodule.span ℤ {windingClassOne ℤ}) (Matrix.of fun _ _ : Fin 1 => torusRatio k) :=
    isPeriodRatio_torus k
  have h := he.eq_det_smul hR isIntegralLagrangian_flatTorus_span_windingClassTwo
    isIntegralLagrangian_flatTorus_span_windingClassOne he'
  rwa [Matrix.det_fin_one, Matrix.of_apply] at h

/-- The invariant form of the torus, divided by its period, has unit period on the first circle. -/
theorem hasUnitPeriods_torus
    (r : Manifold.FlatTorus 2 → Module.RaySpace (EuclideanSpace ℝ (Fin 2))) (k : ℤ) :
    HasUnitPeriods (torusCurve r k) (Submodule.span ℤ {windingClassTwo ℤ})
      fun _ : Fin 1 => ((period : ℂ) + 2 * Real.pi * Complex.I * k)⁻¹ • differential k := by
  let := surfaceChartedSpace k
  have hP := periodOne_add_ne_zero k
  refine ⟨fun _ => Submodule.smul_mem _ _ (differential_mem_holomorphicForms k),
    fun _ => windingClassTwo ℤ, fun _ => proj ∘ FarTopology.PlumbedTorus.segment (pt 1 0), ?_,
    congrArg _ Set.range_const, fun _ => isDualLoop_segmentOne, fun i j => ?_⟩
  · refine Fintype.linearIndependent_iff.2 fun g hg i => ?_
    rw [Fin.sum_univ_one] at hg
    have h : g 0 * periodForm ℤ (windingClassTwo ℤ) (windingClassOne ℤ) = 0 := by
      have h0 := congrArg (fun x => periodForm ℤ x (windingClassOne ℤ)) hg
      exact (LinearMap.map_smul₂ (periodForm ℤ) (g 0) _ _).symm.trans
        (h0.trans (LinearMap.map_zero₂ _ _))
    simpa [periodForm_windingClassTwo_windingClassOne, Subsingleton.elim i 0] using h
  · rw [Subsingleton.elim i j, if_pos rfl]
    refine (intervalIntegral.integral_const_mul _ _).trans ((congrArg _
      (pathIntegral_differential (l := FarTopology.PlumbedTorus.segment (pt 1 0))
        (contDiff_id.smul contDiff_const))).trans ?_)
    have ht := twist_add_one 0
    have hp := potential_add_one 0
    rw [zero_add] at ht hp
    simp [FarTopology.PlumbedTorus.segment, cylinder_apply, pt, ht, hp]
    field_simp
    ring

/-- **Example**: in a coordinate `u` at the point of a torus in which the invariant form is
`(1 + O(u)) du`, the preferred frame of a circle has the value `1 / P` at `b[1 / u] c₀ |0⟩`, up to a
sign, where `P` is the period on that circle. -/
theorem isPreferredFrame_torus_apply
    (r : Manifold.FlatTorus 2 → Module.RaySpace (EuclideanSpace ℝ (Fin 2))) (k : ℤ)
    {e : Module.Dual ℂ (Fock (PointIndex (SphereTorus.markedTorusWith ∅ r) 1))}
    (he : IsPreferredFrame (torusCurve r k) (Submodule.span ℤ {windingClassTwo ℤ}) e) :
    let v := functionMode (fun _ => single (-1) 1) (cMode (Sum.inr 0) 0 (vacuum _))
    e v = ((period : ℂ) + 2 * Real.pi * Complex.I * k)⁻¹ ∨
      e v = -((period : ℂ) + 2 * Real.pi * Complex.I * k)⁻¹ := by
  classical
  have hL := isIntegralLagrangian_flatTorus_span_windingClassTwo
  obtain ⟨d, hd, hd1⟩ := exists_isFormExpansion_differential k
  set P : ℂ := (period : ℂ) + 2 * Real.pi * Complex.I * k
  obtain ⟨e₀, he₀, h, -⟩ := (hasUnitPeriods_torus r k).exists_isPreferredFrame
    (w := fun _ _ => P⁻¹ • d) (q := fun _ : Fin 1 => Sum.inr 0) hL
    (fun _ i => by
      rcases i with p | i
      exacts [(Finset.notMem_empty _ p.2).elim, hd.smul _])
    fun x => ⟨0, (connectedComponent_torus x).ge (Set.mem_univ _), fun k _ => Subsingleton.elim _ _⟩
  have h1 : e₀ (functionMode (fun _ => single (-1) 1) (cMode (Sum.inr 0) 0 (vacuum _))) = P⁻¹ := by
    have : IsEmpty (SphereTorus.markedTorusWith ∅ r).points := ⟨fun p => Finset.notMem_empty _ p.2⟩
    refine Eq.trans ?_ ((h fun _ _ => single (-1) 1).trans ?_)
    · simp [zeroModes]
    · refine (Matrix.det_fin_one _).trans
        ((Connection.residueSum_apply _ _).trans ((Fintype.sum_sum_type _).trans ?_))
      simp [HahnSeries.coeff_single_mul, hd1]
  rcases he.eq_or_eq_neg he₀ hL with rfl | rfl
  exacts [Or.inl h1, Or.inr (congrArg Neg.neg h1)]

end Examples

section Connection

variable {e : ℝ → Module.Dual ℂ (Fock (PointIndex S m))} {t : ℝ}
  {ℓ : PointIndex S m → LaurentSeries ℂ} {θ θ' : ℂ}

/-- The connection form in a frame is unique. -/
theorem isConnectionForm_unique (h : IsConnectionForm e t ℓ θ) (h' : IsConnectionForm e t ℓ θ')
    (he : e t ≠ 0) : θ = θ' := by
  obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 he
  exact mul_right_cancel₀ hv (add_left_cancel ((h v).unique (h' v)))

/-- **The connection form in another frame** has the logarithmic derivative of the quotient as a
further term. -/
theorem isConnectionForm_smul (h : IsConnectionForm e t ℓ θ) {f : ℝ → ℂ} {f' : ℂ}
    (hf : HasDerivAt f f' t) (h0 : f t ≠ 0) :
    IsConnectionForm (fun τ => f τ • e τ) t ℓ (θ + f' / f t) := fun v => by
  refine (hf.mul (h v)).congr_deriv ?_
  simp only [LinearMap.smul_apply, smul_eq_mul]
  field_simp
  ring

end Connection

end FurtherNotions.Ghost.Test

end
