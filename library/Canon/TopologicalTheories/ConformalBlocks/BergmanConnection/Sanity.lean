/-
Tests of the normalised projective connection.
-/
import Canon.TopologicalTheories.ConformalBlocks.BergmanConnection
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SphereForms.Bend
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.PlumbedTorus.PeriodsUnique
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.PlumbedTorus.SecondKind
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SecondKind.Connection
import Canon.Lemmas.Bordism.IntegralLagrangianTorus
import Canon.Lemmas.QuantisationTheory.ProjectiveConnection.Scaling
import Canon.Lemmas.QuantisationTheory.ProjectiveConnection.Subgroup
import Canon.Models.TopologicalTheories.ConformalBlocks.SphereDifferentials

/-!
# Tests of the projective connection

On the sphere the connection vanishes in the stereographic coordinate `z`, and only it.  In the
coordinate `ξ = z / (1 + z²)`, where `z = ξ + ξ³ + 2 ξ⁵ + ⋯`, it is the Schwarzian derivative
`{z, ξ} = 6 + 48 ξ² + ⋯`.  On a torus the periods along `L` fix the forms with one pole and
with them the connection, and a coordinate has exactly one series.
-/

noncomputable section

open BordismB HahnSeries LaurentSeries Filter Polynomial
open scoped Manifold ContDiff Topology

namespace FarTopology.ConformalBlocks.BergmanConnectionTests

open SphereDifferentials

attribute [local instance] RoundSphere.fact_finrank RoundSphere.chartedSpace sphereChartedSpace

/-- The pole of order `m + 2` has coefficient one. -/
theorem pole_coeff {S : BordismB.ClosedOrientedManifold 2} [ChartedSpace ℂ S.carrier]
    {L : Submodule ℤ (AlgebraicTopology.singularCohomologyB ℤ S.carrier ℤ 1)} {x : S.carrier}
    {ξ : OpenPartialHomeomorph S.carrier ℂ} {m : ℕ} {η : CovectorField S.carrier}
    {c : LaurentSeries ℂ} (h : IsNormalisedSecondKind S L x ξ m η c) :
    c.coeff (-((m : ℤ) + 2)) = 1 := by
  simpa using h.2.2.1 (-((m : ℤ) + 2)) (by omega)

/-- In the coordinate `z` the connection of the sphere is zero. -/
theorem series_standard (s : LaurentSeries ℂ) :
    IsProjectiveConnectionSeries (ClosedOrientedManifold.sphere 2) ⊥ origin
        (coordinate (OpenPartialHomeomorph.refl ℂ)) s ↔ s = 0 := by
  have hex : ∀ m : ℕ, ∃ η : CovectorField (ClosedOrientedManifold.sphere 2).carrier,
      IsNormalisedSecondKind (ClosedOrientedManifold.sphere 2) ⊥ origin
        (coordinate (OpenPartialHomeomorph.refl ℂ)) m η (single (-((m : ℤ) + 2)) 1) := by
    intro m
    obtain ⟨η, d, hd, -, hη⟩ := exists_isNormalisedSecondKind isChange_refl ⊥ (m := m)
      (P := X ^ (m + 1)) (R := 0) fun z _ _ => by simp
    have hd0 : d = 0 := IsExpansionAtZero.eq_zero_series (hd.of_eventuallyEq
      (Eventually.of_forall fun x => by simp))
    exact ⟨η, by simpa [hd0] using hη⟩
  constructor
  · rintro ⟨-, η, c, hc, hneg, hs⟩
    ext n
    rcases lt_or_ge n 0 with hn | hn
    · simpa using hneg n hn
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    rw [hs k]
    refine (mul_eq_zero_of_right _ (Finset.sum_eq_zero fun m hm => ?_)).trans (by simp)
    obtain ⟨η', hη'⟩ := hex m
    rw [series_unique isChange_refl (hc m) hη', HahnSeries.coeff_single_of_ne, mul_zero]
    have := Finset.mem_range.1 hm
    omega
  · rintro rfl
    choose η hη using hex
    refine ⟨isChange_refl.isChartAt, η, _, hη, fun _ _ => rfl, fun k => ?_⟩
    refine ((mul_eq_zero_of_right _ (Finset.sum_eq_zero fun m hm => ?_)).trans (by simp)).symm
    rw [HahnSeries.coeff_single_of_ne, mul_zero]
    have := Finset.mem_range.1 hm
    omega

/-- In the bent coordinate the connection begins `6 + 48 ξ²`, the Schwarzian of `z`. -/
theorem series_bend {s : LaurentSeries ℂ}
    (h : IsProjectiveConnectionSeries (ClosedOrientedManifold.sphere 2) ⊥ origin
      (coordinate bendChange) s) :
    s.coeff 0 = 6 ∧ s.coeff 2 = 48 := by
  obtain ⟨-, η, c, hc, -, hs⟩ := h
  obtain ⟨η', c', hc', a0, a2, b1, c0⟩ := exists_forms_bend
  have e : ∀ m, c m = c' m := fun m => series_unique isChange_bend (hc m) (hc' m)
  refine ⟨?_, ?_⟩
  · rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl, hs 0]
    simp [e, a0]
  · rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, hs 2]
    simp [e, Finset.sum_range_succ, a2, b1, c0]
    norm_num

/-- In the bent coordinate a series of the connection exists. -/
theorem exists_series_bend_connection :
    ∃ s, IsProjectiveConnectionSeries (ClosedOrientedManifold.sphere 2) ⊥ origin
      (coordinate bendChange) s := by
  obtain ⟨η, c, hc, -⟩ := exists_forms_bend
  let F : ℤ → ℂ := fun k => if k < 0 then 0
    else 6 * ∑ m ∈ Finset.range (k.toNat + 1), (m + 1 : ℂ) * (c m).coeff (k - m)
  have hF : BddBelow (Function.support F) :=
    ⟨0, fun k hk => le_of_not_gt fun hlt => hk (if_pos hlt)⟩
  refine ⟨HahnSeries.ofSuppBddBelow F hF, isChange_bend.isChartAt, η, c, hc,
    fun k hk => if_pos hk, fun k => ?_⟩
  show F k = _
  simp [F]

/-- Off a coordinate centred at the point there is no series: at the pole at infinity none. -/
theorem not_series_off_source (s : LaurentSeries ℂ)
    {x : (ClosedOrientedManifold.sphere 2).carrier} (hx : x ∉ zChart.source) :
    ¬ IsProjectiveConnectionSeries (ClosedOrientedManifold.sphere 2) ⊥ x
      (coordinate bendChange) s :=
  fun h => hx h.1.2.1.1

/-- For a Lagrangian subgroup every coordinate at a point of a closed Riemann surface has exactly
one series. -/
theorem existsUnique_series_of_isCupLagrangian {S : BordismB.ClosedOrientedManifold 2}
    (C : ComplexStructure S)
    {L : Submodule ℤ (AlgebraicTopology.singularCohomologyB ℤ S.carrier ℤ 1)}
    (hL : S.IsCupLagrangian L) {x : S.carrier} {ξ : OpenPartialHomeomorph S.carrier ℂ}
    (hξ : letI := C.chartedSpace; ξ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S.carrier)
    (hx : x ∈ ξ.source) (hξx : ξ x = 0) :
    letI := C.chartedSpace
    ∃! s, IsProjectiveConnectionSeries S L x ξ s := by
  let := C.chartedSpace
  obtain ⟨s, hs⟩ := exists_isProjectiveConnectionSeries C hL hξ hx hξx
  exact ⟨s, hs, fun s' hs' =>
    isProjectiveConnectionSeries_unique C hL Filter.EventuallyEq.rfl hs' hs⟩

/-- **Weight two.**  In the coordinate `a ξ` the coefficient of degree `k` is that in `ξ` divided
by `a ^ (k + 2)`, as for a quadratic differential. -/
theorem series_scaled {S : BordismB.ClosedOrientedManifold 2} (C : ComplexStructure S)
    {L : Submodule ℤ (AlgebraicTopology.singularCohomologyB ℤ S.carrier ℤ 1)}
    (hL : S.IsCupLagrangian L) {x : S.carrier} {ξ : OpenPartialHomeomorph S.carrier ℂ} {a : ℂ}
    (ha : a ≠ 0) {s t : LaurentSeries ℂ}
    (h : letI := C.chartedSpace; IsProjectiveConnectionSeries S L x ξ s)
    (ht : letI := C.chartedSpace
      IsProjectiveConnectionSeries S L x
        (QuantisationTheory.ProjectiveConnection.scaled ξ ha) t) (k : ℤ) :
    t.coeff k = s.coeff k / a ^ (k + 2) :=
  QuantisationTheory.ProjectiveConnection.series_scaled_coeff C hL ha h ht k

section Torus

open PlumbedTorus Manifold.FlatTorus

/-- On a torus the periods along a circle leave no room to add a holomorphic form: two normalised
forms differing by a multiple of the differential are equal. -/
theorem torus_periods_normalise (k : ℤ) {m : ℕ} {a : ℂ}
    {η : CovectorField (Manifold.FlatTorus 2)} {c c' : LaurentSeries ℂ}
    {ξ : OpenPartialHomeomorph BordismB.flatTorus.carrier ℂ}
    (h : letI := surfaceChartedSpace k
      IsNormalisedSecondKind BordismB.flatTorus (Submodule.span ℤ {windingClassTwo ℤ})
        (Manifold.FlatTorus.proj (pt 0 (1 / 2))) ξ m η c)
    (h' : letI := surfaceChartedSpace k
      IsNormalisedSecondKind BordismB.flatTorus (Submodule.span ℤ {windingClassTwo ℤ})
        (Manifold.FlatTorus.proj (pt 0 (1 / 2))) ξ m
        (η + a • differential k) c') :
    a = 0 := by
  let := surfaceChartedSpace k
  have hl : ContDiff ℝ ∞ (PlumbedTorus.segment (pt 1 0)) := contDiff_id.smul contDiff_const
  have hmem : ∀ t, Manifold.FlatTorus.proj (PlumbedTorus.segment (pt 1 0) t) ∈
      ({Manifold.FlatTorus.proj (pt 0 (1 / 2))}ᶜ : Set (Manifold.FlatTorus 2)) := fun t e => by
    obtain ⟨n, hn⟩ := Manifold.FlatTorus.proj_eq_proj_iff.1 e 1
    simp [PlumbedTorus.segment, pt] at hn
    have h2 : (1 : ℝ) = ((2 * n : ℤ) : ℝ) := by push_cast; linarith
    have h3 : (1 : ℤ) = 2 * n := by exact_mod_cast h2
    omega
  have hw := Submodule.mem_span_singleton_self (R := ℤ) (windingClassTwo ℤ)
  have h0 := h.2.1 _ hw _ isDualLoop_segmentOne (Set.range_subset_iff.2 hmem)
  have h1 := h'.2.1 _ hw _ isDualLoop_segmentOne (Set.range_subset_iff.2 hmem)
  have hint := (PlumbedTorus.continuous_apply_velocity h.1 isOpen_compl_singleton hl hmem).intervalIntegrable
    0 1 (μ := MeasureTheory.volume)
  have hd := ((PlumbedTorus.continuous_apply_velocity (k := k) (differential_mem_holomorphicForms k) isOpen_univ
    hl fun _ => Set.mem_univ _).const_mul a).intervalIntegrable 0 1 (μ := MeasureTheory.volume)
  have hsum : pathIntegral (η + a • differential k)
      (Manifold.FlatTorus.proj ∘ PlumbedTorus.segment (pt 1 0)) =
      pathIntegral η (Manifold.FlatTorus.proj ∘ PlumbedTorus.segment (pt 1 0)) +
        a * pathIntegral (differential k) (Manifold.FlatTorus.proj ∘ PlumbedTorus.segment (pt 1 0)) :=
    (intervalIntegral.integral_add hint hd).trans
      (congrArg _ (intervalIntegral.integral_const_mul _ _))
  replace hsum := h1.symm.trans
    (hsum.trans (congrArg₂ (· + ·) h0 (congrArg (a * ·) (pathIntegral_differential hl))))
  rw [zero_add] at hsum
  refine (mul_eq_zero.1 hsum.symm).resolve_right fun e => ?_
  have e' := congrArg Complex.re e
  have hp := potential_add_one 0
  rw [zero_add] at hp
  simp [PlumbedTorus.segment, cylinder_apply, pt, hp] at e'
  have := strictMono_potential zero_lt_one
  linarith

/-- On a torus the periods along one circle fix the connection: in any coordinate it has one
series. -/
theorem series_torus_unique (k : ℤ) {ξ : OpenPartialHomeomorph BordismB.flatTorus.carrier ℂ}
    {s s' : LaurentSeries ℂ}
    (h : letI := surfaceChartedSpace k
      IsProjectiveConnectionSeries BordismB.flatTorus (Submodule.span ℤ {windingClassTwo ℤ})
        (Manifold.FlatTorus.proj (pt 0 (1 / 2))) ξ s)
    (h' : letI := surfaceChartedSpace k
      IsProjectiveConnectionSeries BordismB.flatTorus (Submodule.span ℤ {windingClassTwo ℤ})
        (Manifold.FlatTorus.proj (pt 0 (1 / 2))) ξ s') :
    s = s' := by
  obtain ⟨hξ, η, c, hc, hneg, hs⟩ := h
  obtain ⟨-, η', c', hc', hneg', hs'⟩ := h'
  have e : ∀ m, c m = c' m := fun m => PlumbedTorus.expansion_unique hξ (hc m) (hc' m)
  ext n
  rcases lt_or_ge n 0 with hn | hn
  · rw [hneg n hn, hneg' n hn]
  obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  simp only [hs j, hs' j, e]

/-- **The connection sees the subgroup**: in one coordinate on a torus the series normalised on
the subgroups of the two circles differ, so no normalisation which forgets `L` gives both. -/
theorem exists_series_subgroup_ne :
    ∃ (C : ComplexStructure BordismB.flatTorus) (x : BordismB.flatTorus.carrier)
      (ξ : OpenPartialHomeomorph BordismB.flatTorus.carrier ℂ) (s t : LaurentSeries ℂ),
      letI := C.chartedSpace
      IsProjectiveConnectionSeries BordismB.flatTorus (Submodule.span ℤ {windingClassOne ℤ}) x ξ s ∧
        IsProjectiveConnectionSeries BordismB.flatTorus (Submodule.span ℤ {windingClassTwo ℤ})
          x ξ t ∧ s ≠ t :=
  QuantisationTheory.ProjectiveConnection.exists_series_ne

/-- **Example**: on a torus a coordinate at a point has a series of the connection normalised on a
circle, and only one. -/
theorem exists_series_torus (k : ℤ) :
    letI := surfaceChartedSpace k
    ∃ ξ : OpenPartialHomeomorph BordismB.flatTorus.carrier ℂ,
      ∃! s, IsProjectiveConnectionSeries BordismB.flatTorus
        (Submodule.span ℤ {windingClassTwo ℤ}) (Manifold.FlatTorus.proj (pt 0 (1 / 2))) ξ s := by
  let := surfaceChartedSpace k
  let : ChartedSpace ℂ (Manifold.FlatTorus 2) := chartedSpace k
  have := isManifold (k := k)
  refine ⟨torusChart k (pt 0 (1 / 2)) ≫ₕ
    (Homeomorph.addRight (-cylinder k (pt 0 (1 / 2)))).toOpenPartialHomeomorph, ?_⟩
  obtain ⟨s, hs⟩ := exists_isProjectiveConnectionSeries (torusStructure k)
    isIntegralLagrangian_flatTorus_span_windingClassTwo
    (x := Manifold.FlatTorus.proj (pt 0 (1 / 2)))
    (ξ := torusChart k (pt 0 (1 / 2)) ≫ₕ
      (Homeomorph.addRight (-cylinder k (pt 0 (1 / 2)))).toOpenPartialHomeomorph)
    (PoleSphere.trans_mem_maximalAtlas (mem_maximalAtlas _)
      (differentiable_id.add_const _).differentiableOn
      (differentiable_id.add_const _).differentiableOn)
    ⟨proj_mem_torusChart_source _, Set.mem_univ _⟩
    (by show torusChart k _ _ + _ = 0; rw [torusChart_proj]; simp)
  exact ⟨s, hs, fun s' hs' => series_torus_unique k hs' hs⟩

end Torus

end FarTopology.ConformalBlocks.BergmanConnectionTests

end
